import java.io.*;
import java.nio.charset.StandardCharsets;
import java.util.*;

import org.semanticweb.HermiT.Configuration;
import org.semanticweb.HermiT.Reasoner;
import org.semanticweb.owlapi.apibinding.OWLManager;
import org.semanticweb.owlapi.model.*;
import org.semanticweb.owlapi.reasoner.*;

/**
 * Persistent JVM batch runner for HermiT (using owlready2's bundled HermiT.jar).
 *
 * Reads tab-separated commands from stdin and writes one JSON line per command to stdout:
 *   CLASSIFY\t<nt_path>
 *   MERGE\t<nt_path_1>\t<nt_path_2>\t<a1=b1,a2=b2,...>
 *   FACTS\t<nt_path>     CLASSIFY, plus the properties entailed functional
 *   QUIT
 */
public class HermitBatch {
  private static final String OWL_NOTHING = "http://www.w3.org/2002/07/owl#Nothing";
  private static final String OWL_THING = "http://www.w3.org/2002/07/owl#Thing";

  private static String localName(String iri) {
    int h = iri.lastIndexOf('#');
    int s = iri.lastIndexOf('/');
    int i = Math.max(h, s);
    return (i >= 0 && i + 1 < iri.length()) ? iri.substring(i + 1) : iri;
  }

  private static String jsonStr(String s) {
    StringBuilder sb = new StringBuilder(s.length() + 2);
    sb.append('"');
    for (int i = 0; i < s.length(); i++) {
      char c = s.charAt(i);
      switch (c) {
        case '"': sb.append("\\\""); break;
        case '\\': sb.append("\\\\"); break;
        case '\n': sb.append("\\n"); break;
        case '\r': sb.append("\\r"); break;
        case '\t': sb.append("\\t"); break;
        default:
          if (c < 0x20) {
            sb.append(String.format("\\u%04x", (int) c));
          } else {
            sb.append(c);
          }
      }
    }
    sb.append('"');
    return sb.toString();
  }

  private static void appendStrList(StringBuilder sb, Collection<String> items) {
    sb.append('[');
    boolean first = true;
    for (String s : items) {
      if (!first) sb.append(',');
      first = false;
      sb.append(jsonStr(s));
    }
    sb.append(']');
  }

  private static String classifyOntology(OWLOntology ont, Set<String> c1, Set<String> c2) {
    return classifyOntology(ont, c1, c2, false);
  }

  private static String classifyOntology(OWLOntology ont, Set<String> c1, Set<String> c2, boolean withFunc) {
    Configuration cfg = new Configuration();
    cfg.throwInconsistentOntologyException = false;
    Reasoner reasoner = new Reasoner(cfg, ont);
    try {
      boolean consistent = reasoner.isConsistent();
      List<String> functional = new ArrayList<String>();
      List<String> unsat = new ArrayList<String>();
      List<List<String>> eqGroups = new ArrayList<List<String>>();
      List<String[]> subs = new ArrayList<String[]>();

      if (consistent) {
        reasoner.precomputeInferences(InferenceType.CLASS_HIERARCHY);

        Node<OWLClass> bottom = reasoner.getBottomClassNode();
        List<String> bottomGroup = new ArrayList<String>();
        for (OWLClass c : bottom.getEntities()) {
          String iri = c.getIRI().toString();
          bottomGroup.add(iri);
          if (!iri.equals(OWL_NOTHING)) {
            unsat.add(iri);
          }
        }
        Collections.sort(bottomGroup);
        Collections.sort(unsat);
        if (bottomGroup.size() > 1) {
          eqGroups.add(bottomGroup);
        }

        Node<OWLClass> top = reasoner.getTopClassNode();
        List<String> topGroup = new ArrayList<String>();
        for (OWLClass c : top.getEntities()) {
          topGroup.add(c.getIRI().toString());
        }
        Collections.sort(topGroup);
        if (topGroup.size() > 1) {
          eqGroups.add(topGroup);
        }

        Set<String> seenEq = new HashSet<String>();
        for (OWLClass c : bottom.getEntities()) seenEq.add(c.getIRI().toString());
        for (OWLClass c : top.getEntities()) seenEq.add(c.getIRI().toString());

        for (OWLClass c : ont.getClassesInSignature()) {
          String ciri = c.getIRI().toString();
          if (ciri.equals(OWL_NOTHING) || ciri.equals(OWL_THING)) continue;
          if (!seenEq.contains(ciri)) {
            Node<OWLClass> eqNode = reasoner.getEquivalentClasses(c);
            List<String> grp = new ArrayList<String>();
            for (OWLClass e : eqNode.getEntities()) {
              String eiri = e.getIRI().toString();
              grp.add(eiri);
              seenEq.add(eiri);
            }
            if (grp.size() > 1) {
              Collections.sort(grp);
              eqGroups.add(grp);
            }
          }
          if (bottom.contains(c)) continue;
          NodeSet<OWLClass> supers = reasoner.getSuperClasses(c, true);
          for (Node<OWLClass> supNode : supers.getNodes()) {
            for (OWLClass s : supNode.getEntities()) {
              String siri = s.getIRI().toString();
              if (!siri.equals(ciri)) {
                subs.add(new String[] { ciri, siri });
              }
            }
          }
        }
        if (withFunc) {
          OWLDataFactory df = ont.getOWLOntologyManager().getOWLDataFactory();
          for (OWLObjectProperty p : ont.getObjectPropertiesInSignature()) {
            if (reasoner.isEntailed(df.getOWLFunctionalObjectPropertyAxiom(p))) {
              functional.add(p.getIRI().toString());
            }
          }
          for (OWLDataProperty p : ont.getDataPropertiesInSignature()) {
            if (reasoner.isEntailed(df.getOWLFunctionalDataPropertyAxiom(p))) {
              functional.add(p.getIRI().toString());
            }
          }
          Collections.sort(functional);
        }
      }

      StringBuilder sb = new StringBuilder(4096);
      sb.append("{\"consistent\":").append(consistent ? "true" : "false");
      sb.append(",\"unsat\":");
      appendStrList(sb, unsat);
      sb.append(",\"eq\":[");
      for (int i = 0; i < eqGroups.size(); i++) {
        if (i > 0) sb.append(',');
        appendStrList(sb, eqGroups.get(i));
      }
      sb.append("],\"sub\":[");
      for (int i = 0; i < subs.size(); i++) {
        if (i > 0) sb.append(',');
        sb.append('[').append(jsonStr(subs.get(i)[0])).append(',').append(jsonStr(subs.get(i)[1])).append(']');
      }
      sb.append(']');
      if (c1 != null) {
        List<String> l1 = new ArrayList<String>(c1);
        Collections.sort(l1);
        sb.append(",\"c1\":");
        appendStrList(sb, l1);
      }
      if (c2 != null) {
        List<String> l2 = new ArrayList<String>(c2);
        Collections.sort(l2);
        sb.append(",\"c2\":");
        appendStrList(sb, l2);
      }
      if (withFunc) {
        sb.append(",\"functional\":");
        appendStrList(sb, functional);
      }
      sb.append('}');
      return sb.toString();
    } finally {
      reasoner.dispose();
    }
  }

  private static String handleClassify(String path) throws Exception {
    OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
    OWLOntology ont = mgr.loadOntologyFromOntologyDocument(new File(path));
    Set<String> c1 = new HashSet<String>();
    for (OWLClass c : ont.getClassesInSignature()) {
      String iri = c.getIRI().toString();
      if (!iri.equals(OWL_NOTHING) && !iri.equals(OWL_THING)) c1.add(iri);
    }
    try {
      return classifyOntology(ont, c1, null);
    } finally {
      mgr.removeOntology(ont);
    }
  }

  private static String handleFacts(String path) throws Exception {
    OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
    OWLOntology ont = mgr.loadOntologyFromOntologyDocument(new File(path));
    Set<String> c1 = new HashSet<String>();
    for (OWLClass c : ont.getClassesInSignature()) {
      String iri = c.getIRI().toString();
      if (!iri.equals(OWL_NOTHING) && !iri.equals(OWL_THING)) c1.add(iri);
    }
    try {
      return classifyOntology(ont, c1, null, true);
    } finally {
      mgr.removeOntology(ont);
    }
  }

  private static String handleMerge(String path1, String path2, String eqSpec) throws Exception {
    OWLOntologyManager m1 = OWLManager.createOWLOntologyManager();
    OWLOntologyManager m2 = OWLManager.createOWLOntologyManager();
    OWLOntology o1 = m1.loadOntologyFromOntologyDocument(new File(path1));
    OWLOntology o2 = m2.loadOntologyFromOntologyDocument(new File(path2));

    Map<String, OWLClass> cls1 = new HashMap<String, OWLClass>();
    Map<String, OWLClass> cls2 = new HashMap<String, OWLClass>();
    Set<String> c1 = new HashSet<String>();
    Set<String> c2 = new HashSet<String>();
    for (OWLClass c : o1.getClassesInSignature()) {
      String iri = c.getIRI().toString();
      if (!iri.equals(OWL_NOTHING) && !iri.equals(OWL_THING)) {
        cls1.put(localName(iri), c);
        c1.add(iri);
      }
    }
    for (OWLClass c : o2.getClassesInSignature()) {
      String iri = c.getIRI().toString();
      if (!iri.equals(OWL_NOTHING) && !iri.equals(OWL_THING)) {
        cls2.put(localName(iri), c);
        c2.add(iri);
      }
    }

    Map<String, OWLObjectProperty> op1 = new HashMap<String, OWLObjectProperty>();
    Map<String, OWLObjectProperty> op2 = new HashMap<String, OWLObjectProperty>();
    for (OWLObjectProperty p : o1.getObjectPropertiesInSignature()) op1.put(localName(p.getIRI().toString()), p);
    for (OWLObjectProperty p : o2.getObjectPropertiesInSignature()) op2.put(localName(p.getIRI().toString()), p);

    Map<String, OWLDataProperty> dp1 = new HashMap<String, OWLDataProperty>();
    Map<String, OWLDataProperty> dp2 = new HashMap<String, OWLDataProperty>();
    for (OWLDataProperty p : o1.getDataPropertiesInSignature()) dp1.put(localName(p.getIRI().toString()), p);
    for (OWLDataProperty p : o2.getDataPropertiesInSignature()) dp2.put(localName(p.getIRI().toString()), p);

    OWLOntologyManager mgr = OWLManager.createOWLOntologyManager();
    OWLDataFactory df = mgr.getOWLDataFactory();
    OWLOntology merged = mgr.createOntology();
    mgr.addAxioms(merged, o1.getAxioms());
    mgr.addAxioms(merged, o2.getAxioms());

    if (eqSpec != null && !eqSpec.isEmpty()) {
      for (String pair : eqSpec.split(",")) {
        int eq = pair.indexOf('=');
        if (eq <= 0) continue;
        String a = pair.substring(0, eq);
        String b = pair.substring(eq + 1);
        if (cls1.containsKey(a) && cls2.containsKey(b)) {
          mgr.addAxiom(merged, df.getOWLEquivalentClassesAxiom(cls1.get(a), cls2.get(b)));
        } else if (op1.containsKey(a) && op2.containsKey(b)) {
          mgr.addAxiom(merged, df.getOWLEquivalentObjectPropertiesAxiom(op1.get(a), op2.get(b)));
        } else if (dp1.containsKey(a) && dp2.containsKey(b)) {
          mgr.addAxiom(merged, df.getOWLEquivalentDataPropertiesAxiom(dp1.get(a), dp2.get(b)));
        }
      }
    }

    try {
      return classifyOntology(merged, c1, c2);
    } finally {
      mgr.removeOntology(merged);
      m1.removeOntology(o1);
      m2.removeOntology(o2);
    }
  }

  public static void main(String[] args) throws Exception {
    BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
    PrintWriter out = new PrintWriter(new BufferedWriter(new OutputStreamWriter(System.out, StandardCharsets.UTF_8)));
    String line;
    while ((line = in.readLine()) != null) {
      if (line.isEmpty() || line.equals("QUIT")) break;
      String[] parts = line.split("\t", -1);
      try {
        if (parts[0].equals("CLASSIFY") && parts.length >= 2) {
          out.println(handleClassify(parts[1]));
        } else if (parts[0].equals("FACTS") && parts.length >= 2) {
          out.println(handleFacts(parts[1]));
        } else if (parts[0].equals("MERGE") && parts.length >= 4) {
          out.println(handleMerge(parts[1], parts[2], parts[3]));
        } else {
          out.println("{\"error\":" + jsonStr("unknown command: " + line) + "}");
        }
      } catch (Throwable t) {
        out.println("{\"error\":" + jsonStr(t.toString()) + "}");
      }
      out.flush();
    }
  }
}

#!/usr/bin/env python3
"""The Ontology Trilogy: README figures for the three projects, from one file.

  python3 build.py install <repo> <slug>   write the figures and the README blocks
  python3 build.py verify  <repo> <slug>   exit 0 only when both are current
  python3 build.py lint                    check every figure: valid SVG, no outside
                                           resource, no text wider than its box
  python3 build.py selftest                install into copies of the three READMEs
  python3 build.py render <dir>            PNG previews with resvg, for a person

<slug> is ontology-anything, meta-ontology-lean or auto-ontology-mcp. Everything is
generated in memory, so this script alone is the kit: the other two repositories run
it from a copy and need nothing else. Standard library only.
"""
import os
import re
import shutil
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET

W = 1200
SANS = "-apple-system, BlinkMacSystemFont, 'Segoe UI', 'Helvetica Neue', Helvetica, Arial, sans-serif"
MONO = "ui-monospace, SFMono-Regular, Menlo, Consolas, monospace"
SERIF = "Georgia, 'Times New Roman', serif"

THEMES = {
    "light": dict(bg="#FFFFFF", card="#F6F8FA", chip="#FFFFFF", border="#D0D7DE",
                  ink="#1F2328", muted="#59636E", line="#8C959F", on_accent="#FFFFFF",
                  I="#C2410C", II="#6D28D9", III="#0F766E",
                  green="#1A7F37", blue="#0969DA", red="#CF222E", amber="#9A6700"),
    "dark": dict(bg="#0D1117", card="#151B23", chip="#0D1117", border="#3D444D",
                 ink="#F0F6FC", muted="#9198A1", line="#656C76", on_accent="#0D1117",
                 I="#FB923C", II="#A78BFA", III="#2DD4BF",
                 green="#3FB950", blue="#4493F8", red="#F85149", amber="#D29922"),
}

GH = "https://github.com/gogoymh/"
PROJECTS = {
    "ontology-anything": dict(
        num="I", verb="EXTRACT", name="Ontology Anything",
        card=("Any file becomes an ontology,", "with the source of every fact."),
        does="Turns any file into an ontology, with the source of every fact",
        hands="`property_graph` to II, `auto_ontology_mcp` records to III",
        trilogy_before="## Highlights", figure_after="## How It Works"),
    "meta-ontology-lean": dict(
        num="II", verb="VERIFY", name="Meta Ontology Lean",
        card=("Lean checks the mappings", "between groups' ontologies."),
        does="Checks the mappings between groups' ontologies, with Lean as the judge",
        hands="checked mappings to III",
        trilogy_before="## Quick start", figure_after="## How it works"),
    "auto-ontology-mcp": dict(
        num="III", verb="SERVE", name="auto-ontology-mcp",
        card=("Your AI assistant queries it", "with checked SQL and search."),
        does="Keeps ontologies and facts in a store an AI assistant queries with checked SQL and search",
        hands="schemas and known keys back to I",
        trilogy_before="## Why", figure_after="## How it works"),
}
ORDER = ["ontology-anything", "meta-ontology-lean", "auto-ontology-mcp"]
NUMS = {PROJECTS[s]["num"]: s for s in ORDER}

# ---------------------------------------------------------------- text widths
# Helvetica advance widths (1/1000 em). Browsers may pick SF Pro or Segoe UI,
# which run a few percent wider, so the fit check adds a margin on top.
_AFM = dict(zip(
    " !\"#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_`abcdefghijklmnopqrstuvwxyz{|}~",
    [278, 278, 355, 556, 556, 889, 667, 191, 333, 333, 389, 584, 278, 333, 278, 278]
    + [556] * 10
    + [278, 278, 584, 584, 584, 556, 1015, 667, 667, 722, 722, 667, 611, 778, 722, 278, 500, 667,
       556, 833, 722, 778, 667, 778, 722, 667, 611, 722, 667, 944, 667, 667, 611, 278, 278, 278,
       469, 556, 333, 556, 556, 500, 556, 556, 278, 556, 556, 222, 222, 500, 222, 833, 556, 556,
       556, 556, 333, 500, 278, 556, 500, 722, 500, 500, 500, 334, 260, 334, 584]))
_EXTRA = {"·": 278, "→": 1000, "⇄": 1000, "’": 222}


def text_width(s, size, bold=False, font="sans", spacing=0.0):
    if font == "mono":
        w = 0.6 * size * len(s)
    elif font == "serif":
        w = 0.5 * size * len(s)
    else:
        w = sum(_AFM.get(c, _EXTRA.get(c, 600)) for c in s) / 1000 * size
        w *= 1.07 if bold else 1.0
    return w * 1.06 + spacing * len(s)


# ---------------------------------------------------------------- svg writer
def esc(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


def mix(a, b, t):
    pa = [int(a[i:i + 2], 16) for i in (1, 3, 5)]
    pb = [int(b[i:i + 2], 16) for i in (1, 3, 5)]
    return "#" + "".join("%02X" % round(x + (y - x) * t) for x, y in zip(pa, pb))


class Svg:
    def __init__(self, h, title, desc):
        self.h, self.title, self.desc = h, title, desc
        self.out, self.overflow = [], []

    def add(self, s):
        self.out.append(s)

    def rect(self, x, y, w, h, fill, stroke=None, sw=1.0, rx=0):
        s = f'<rect x="{x:g}" y="{y:g}" width="{w:g}" height="{h:g}" rx="{rx:g}" fill="{fill}"'
        if stroke:
            s += f' stroke="{stroke}" stroke-width="{sw:g}"'
        self.add(s + "/>")

    def text(self, x, y, s, size, fill, bold=False, anchor="start", font="sans", spacing=0.0, maxw=None):
        fam = {"sans": SANS, "mono": MONO, "serif": SERIF}[font]
        attrs = f'x="{x:g}" y="{y:g}" font-family="{esc(fam)}" font-size="{size:g}" fill="{fill}"'
        if bold:
            attrs += ' font-weight="700"'
        if anchor != "start":
            attrs += f' text-anchor="{anchor}"'
        if spacing:
            attrs += f' letter-spacing="{spacing:g}"'
        self.add(f"<text {attrs}>{esc(s)}</text>")
        w = text_width(s, size, bold, font, spacing)
        if maxw is not None and w > maxw:
            self.overflow.append(f"'{s}' needs {w:.0f}px, has {maxw:.0f}px")
        return w

    def path(self, d, stroke, sw=1.75, fill="none", dash=None):
        s = f'<path d="{d}" fill="{fill}" stroke="{stroke}" stroke-width="{sw:g}" stroke-linecap="round" stroke-linejoin="round"'
        if dash:
            s += f' stroke-dasharray="{dash}"'
        self.add(s + "/>")

    def head(self, x, y, direction, color, size=7):
        dx, dy = {"r": (1, 0), "l": (-1, 0), "d": (0, 1), "u": (0, -1)}[direction]
        px, py = -dy, dx
        a = (x, y)
        b = (x - dx * size * 1.5 + px * size, y - dy * size * 1.5 + py * size)
        c = (x - dx * size * 1.5 - px * size, y - dy * size * 1.5 - py * size)
        self.add(f'<path d="M{a[0]:g},{a[1]:g} L{b[0]:g},{b[1]:g} L{c[0]:g},{c[1]:g} Z" fill="{color}"/>')

    def render(self):
        return ("\n".join([
            f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {W} {self.h}" width="{W}" height="{self.h}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{esc(self.title)}</title>',
            f'<desc id="desc">{esc(self.desc)}</desc>',
        ] + self.out + ["</svg>"]) + "\n")


# ---------------------------------------------------------------- glyphs
def glyph(svg, num, x, y, c, t):
    """A 48x48 mark per chapter: files into a graph, a checked link, a store."""
    if num == "I":
        for i in range(3):
            svg.rect(x + 2 + i * 4, y + 6 + i * 6, 16, 20, t["card"], c, 1.5, 3)
        for cx, cy in ((36, 10), (44, 30), (30, 40)):
            svg.add(f'<circle cx="{x + cx}" cy="{y + cy}" r="4.5" fill="{c}"/>')
        svg.path(f"M{x + 36},{y + 10} L{x + 44},{y + 30} L{x + 30},{y + 40} Z", c, 1.5)
        svg.path(f"M{x + 24},{y + 24} L{x + 30},{y + 24}", c, 1.5)
    elif num == "II":
        svg.add(f'<circle cx="{x + 10}" cy="{y + 12}" r="5" fill="{c}"/>')
        svg.add(f'<circle cx="{x + 10}" cy="{y + 36}" r="5" fill="none" stroke="{c}" stroke-width="2"/>')
        svg.path(f"M{x + 15},{y + 12} C{x + 26},{y + 12} {x + 26},{y + 36} {x + 15},{y + 36}", c, 1.5, dash="3 3")
        svg.add(f'<circle cx="{x + 36}" cy="{y + 24}" r="11" fill="{c}"/>')
        svg.path(f"M{x + 31},{y + 24} L{x + 35},{y + 28} L{x + 42},{y + 20}", t["on_accent"], 2.5)
    else:
        svg.path(f"M{x + 6},{y + 12} V{y + 36} A14,5 0 0 0 {x + 34},{y + 36} V{y + 12}", c, 2)
        svg.add(f'<ellipse cx="{x + 20}" cy="{y + 12}" rx="14" ry="5" fill="{t["card"]}" stroke="{c}" stroke-width="2"/>')
        svg.path(f"M{x + 6},{y + 24} A14,5 0 0 0 {x + 34},{y + 24}", c, 1.5)
        svg.rect(x + 28, y + 28, 20, 14, c, rx=4)
        svg.path(f"M{x + 32},{y + 42} L{x + 32},{y + 47} L{x + 37},{y + 42}", c, 1.5, fill=c)


def num_badge(svg, cx, cy, num, t, r=9):
    svg.add(f'<circle cx="{cx:g}" cy="{cy:g}" r="{r}" fill="{t[num]}"/>')
    svg.text(cx, cy + 3.6, num, 10 if len(num) < 3 else 8.5, t["on_accent"], bold=True, anchor="middle", font="serif")


# ---------------------------------------------------------------- banner
def banner(slug, theme):
    t, me = THEMES[theme], PROJECTS[slug]
    H = 456
    svg = Svg(H, "The Ontology Trilogy",
              f"Three projects in one loop. I Ontology Anything extracts an ontology from any file. "
              f"II Meta Ontology Lean checks the mappings between ontologies with Lean. III auto-ontology-mcp "
              f"keeps them in a store an AI assistant queries. property_graph goes from I to II, checked mappings "
              f"from II to III, records, concepts and passages from I to III, and schemas and known keys flow back "
              f"from III to I. This is chapter {me['num']}, {me['name']}.")
    svg.rect(0.5, 0.5, W - 1, H - 1, t["bg"], t["border"], 1, 20)
    for i, n in enumerate(("I", "II", "III")):
        svg.add(f'<circle cx="{46 + i * 14}" cy="51" r="5" fill="{t[n]}"/>')
    svg.text(90, 56, "THE ONTOLOGY TRILOGY", 15, t["muted"], bold=True, spacing=2.5)
    svg.text(W - 44, 56, f"Chapter {me['num']} of III", 15, t[me["num"]], bold=True, anchor="end")

    cw, ch, cy = 344, 212, 124
    xs = [44, 428, 812]
    mid = [x + cw / 2 for x in xs]
    line = t["line"]
    # I -> III, over the top
    svg.path(f"M{mid[0]},{cy - 2} V102 Q{mid[0]},92 {mid[0] + 10},92 H{mid[2] - 10} Q{mid[2]},92 {mid[2]},102 V{cy - 9}", line)
    svg.head(mid[2], cy - 2, "d", line)
    lab = "records, concepts and passages"
    lw = text_width(lab, 14)
    svg.rect(W / 2 - lw / 2 - 12, 81, lw + 24, 22, t["bg"])
    svg.text(W / 2, 97, lab, 14, t["muted"], anchor="middle")
    # III -> I, under the bottom
    by = 416
    svg.path(f"M{mid[2]},{cy + ch + 2} V{by - 10} Q{mid[2]},{by} {mid[2] - 10},{by} H{mid[0] + 10} Q{mid[0]},{by} {mid[0]},{by - 10} V{cy + ch + 9}", line)
    svg.head(mid[0], cy + ch + 2, "u", line)
    lab = "schemas and known keys flow back"
    lw = text_width(lab, 14)
    svg.rect(W / 2 - lw / 2 - 12, by - 11, lw + 24, 22, t["bg"])
    svg.text(W / 2, by + 5, lab, 14, t["muted"], anchor="middle")

    for i, s in enumerate(ORDER):
        p, x = PROJECTS[s], xs[i]
        c, here = t[p["num"]], s == slug
        if here:
            svg.rect(x, cy, cw, ch, mix(t["card"], c, 0.08), c, 2.5, 16)
        else:
            svg.rect(x, cy, cw, ch, t["card"], t["border"], 1.5, 16)
        nw = svg.text(x + 28, cy + 62, p["num"], 44, c, bold=True, font="serif")
        svg.text(x + 28 + nw + 10, cy + 57, p["verb"], 14, c, bold=True, spacing=2.2, maxw=cw - 56 - nw - 10 - 60)
        glyph(svg, p["num"], x + cw - 76, cy + 22, c, t)
        svg.text(x + 28, cy + 106, p["name"], 25, t["ink"], bold=True, maxw=cw - 56)
        for j, l in enumerate(p["card"]):
            svg.text(x + 28, cy + 134 + j * 23, l, 16.5, t["muted"], maxw=cw - 56)
        if here:
            pw = text_width("YOU ARE HERE", 11.5, True, spacing=1.5) + 22
            svg.rect(x + cw - 24 - pw, cy + ch - 38, pw, 22, c, rx=11)
            svg.text(x + cw - 24 - pw / 2, cy + ch - 23, "YOU ARE HERE", 11.5, t["on_accent"], bold=True, anchor="middle", spacing=1.5)
        if i < 2:
            ax = x + cw
            svg.path(f"M{ax + 6},{cy + ch / 2} H{ax + 30}", line)
            svg.head(ax + 36, cy + ch / 2, "r", line)
            svg.path(f"M{ax + 20},{cy + ch / 2 + 14} V{cy + ch + 20}", t["border"], 1.5, dash="2 4")
            lab, f = (("property_graph", "mono"), ("checked mappings", "sans"))[i]
            lw = text_width(lab, 14, font=f)
            svg.rect(ax + 20 - lw / 2 - 12, cy + ch + 22, lw + 24, 28, t["chip"], t["border"], 1, 14)
            svg.text(ax + 20, cy + ch + 41, lab, 14, t["ink"], anchor="middle", font=f)
    return svg


# ---------------------------------------------------------------- how-it-works figures
# A column: (step, title, items, footnote). An item: text, or (text, kind, extra):
#   ("tag", "0 AI calls")   a right-aligned note      ("dot", color)  a status dot
#   ("from", "I")           a chip tinted by another chapter of the trilogy
#   ("sub", None)           a note under the item above, without a chip
FIGURES = {
    "ontology-anything": dict(
        title="Proof before output",
        cols=[
            ("IN", "Any file", ["text · PDF · Word · HWP", "slides · sheets · e-mail",
                                 "images", "audio · video", "tables · code · chats"],
             "Routed by magic bytes."),
            ("READ", "Cheapest path first", [("tables", "tag", "0 AI calls"),
                                             ("plain sentences", "tag", "0 AI calls"),
                                             ("prose", "tag", "model"),
                                             ("media", "tag", "two hearings")],
             "Rules come from your schema."),
            ("PROVE", "Quote in the source?", [("found: kept", "dot", "green"),
                                               ("with page, cell or time", "sub", None),
                                               ("not found: held", "dot", "amber"),
                                               ("with the reason why", "sub", None)],
             "Nothing is dropped silently."),
            ("OUT", "Any format", [("property_graph", "from", "II"), ("auto_ontology_mcp", "from", "III"),
                                   "JSON-LD · Turtle", "Neo4j CSV · GraphML", "Mermaid"],
             "One flag: -f <format>"),
        ],
        arrows=["r", "r", "r"],
        badge="SCHEMA FIRST",
        band="Types, keys, enums and cardinality come from your schema: strict keeps to it, hybrid adds suggestions, auto writes one.",
        alt="How Ontology Anything works: any file (documents, slides, sheets, images, audio, video, tables, code, chats) "
            "is read by the cheapest path first (tables and plain sentences with zero AI calls, prose by a model, media "
            "confirmed by two hearings). A fact is kept with its page, cell or time only when its quote is found in the "
            "source, and held with a reason otherwise. One flag writes any format, including property_graph for Meta "
            "Ontology Lean and auto_ontology_mcp for auto-ontology-mcp."),
    "meta-ontology-lean": dict(
        title="How a mapping gets checked",
        cols=[
            ("READ", "One rule model", ["RDFS · OWL", "schema.org style", ("property_graph", "from", "I"),
                                        "shared layers above them"],
             "Unread rules are listed."),
            ("PROPOSE", "Candidate mappings", ["declared by a side", "shared key values", "AI proposals",
                                               "same names", ("iri values", "from", "I")],
             "From agents, people or data."),
            ("CHECK", "In a fixed order", [("decisions", "tag", "1"), ("declared by both", "tag", "2"),
                                           ("backed by the data", "tag", "3"), ("everything else", "tag", "4"),
                                           ("wrong targets tried", "dot", "II")],
             "Trusted results feed the next."),
            ("DECIDE", "One status each", [("match", "dot", "green"), ("difference", "dot", "blue"),
                                           ("conflict", "dot", "red"), ("unconfirmed", "dot", "muted"),
                                           ("residual", "dot", "amber")],
             "A conflict exits with code 1."),
        ],
        arrows=["r", "r", "r"],
        badge="LEAN KERNEL",
        band="Each proved item becomes a theorem checked by decide +kernel. Eight theorems about the judge, no sorry.",
        alt="How Meta Ontology Lean works: RDFS and OWL, schema.org style and Ontology Anything property_graph files "
            "are read into one rule model. Candidate mappings come from declarations, shared key values, AI "
            "proposals, same names and iri values. They are checked in a fixed order (decisions, mappings declared "
            "by both sides, mappings backed by the data, everything else) and against wrong targets, and each ends "
            "as match, difference, conflict, unconfirmed or residual. Every proved item is a theorem the Lean kernel "
            "checks."),
    "auto-ontology-mcp": dict(
        title="How your assistant asks and remembers",
        cols=[
            ("BRING", "What you share", ["receipts · statements", "papers · book notes", "screenshots",
                                         ("auto_ontology_mcp", "from", "I"), ("checked mappings", "from", "II")],
             "Every fact keeps its source."),
            ("MODEL", "Your client's model", ["Claude Code · Codex", "Cursor · VS Code", "OpenClaw · Hermes",
                                               "Claude, ChatGPT apps"],
             "It does every language step."),
            ("SERVER", "auto-ontology-mcp", ["scan · profile · keys", "check_answerable", "validate_sql",
                                              ("run_sql", "tag", "read-only")],
             "No model or API key of its own."),
            ("STORE", "Local and yours", ["ontology.db", "knowledge.sqlite", "full-text search",
                                          "Obsidian vault", ("your databases", "tag", "read-only")],
             "Connected data is only read."),
        ],
        arrows=["r", "lr", "lr"],
        badge="CHECKED SQL",
        band="validate_sql catches what text-to-SQL gets quietly wrong: unknown joins, near-miss literals, fan-out.",
        alt="How auto-ontology-mcp works: you share receipts, papers, notes and screenshots, plus auto_ontology_mcp "
            "output from Ontology Anything and checked mappings from Meta Ontology Lean. The model in your MCP client "
            "(Claude Code, Codex, Cursor, VS Code, OpenClaw, Hermes, the Claude and ChatGPT apps) does every language "
            "step. The server scans, infers keys, checks answerability, validates SQL and runs it read-only, and keeps "
            "ontology.db, knowledge.sqlite with full-text search and an Obsidian vault on your machine. Connected "
            "databases are only read."),
}


def figure(slug, theme):
    t, me, fig = THEMES[theme], PROJECTS[slug], FIGURES[slug]
    c = t[me["num"]]
    H = 548
    svg = Svg(H, f"{me['name']}: {fig['title']}", fig["alt"])
    svg.rect(0.5, 0.5, W - 1, H - 1, t["bg"], t["border"], 1, 20)
    num_badge(svg, 44, 51, me["num"], t, r=11)
    svg.text(64, 56, f"{me['verb']} · {me['name'].upper()}", 15, c, bold=True, spacing=2)
    svg.text(W - 30, 56, "THE ONTOLOGY TRILOGY", 13, t["muted"], bold=True, anchor="end", spacing=2.2)
    svg.text(32, 98, fig["title"], 30, t["ink"], bold=True, maxw=W - 64)

    cw, cy, ch, x0, gap = 252, 128, 320, 30, 44
    for i, (step, title, items, foot) in enumerate(fig["cols"]):
        x = x0 + i * (cw + gap)
        svg.rect(x, cy, cw, ch, t["card"], t["border"], 1.5, 16)
        svg.text(x + 18, cy + 32, step, 12.5, c, bold=True, spacing=2.2)
        svg.text(x + 18, cy + 60, title, 19, t["ink"], bold=True, maxw=cw - 36)
        for j, it in enumerate(items):
            iy = cy + 76 + j * 40
            label, kind, extra = (it, None, None) if isinstance(it, str) else it
            tx, room = x + 28, cw - 56
            if kind == "sub":
                svg.text(x + 46, iy + 11, label, 14, t["muted"], maxw=cw - 74)
                continue
            if kind == "from":
                fc = t[extra]
                svg.rect(x + 14, iy, cw - 28, 32, mix(t["chip"], fc, 0.12), mix(t["border"], fc, 0.5), 1, 8)
                num_badge(svg, x + 33, iy + 16, extra, t)
                tx, room = x + 50, cw - 78
            else:
                svg.rect(x + 14, iy, cw - 28, 32, t["chip"], t["border"], 1, 8)
            if kind == "dot":
                svg.add(f'<circle cx="{x + 32}" cy="{iy + 16}" r="5" fill="{t[extra]}"/>')
                tx, room = x + 46, cw - 74
            if kind == "tag":
                tw = svg.text(x + cw - 28, iy + 21, extra, 13, t["muted"], anchor="end",
                              font="mono" if extra.isdigit() else "sans")
                room -= tw + 10
            svg.text(tx, iy + 21, label, 15, t["ink"], font="mono" if "_" in label else "sans", maxw=room)
        svg.text(x + 18, cy + ch - 18, foot, 13.5, t["muted"], maxw=cw - 36)
        if i < 3:
            ax, ay = x + cw, cy + ch / 2
            svg.path(f"M{ax + 10},{ay} H{ax + gap - 10}", t["line"])
            svg.head(ax + gap - 6, ay, "r", t["line"])
            if fig["arrows"][i] == "lr":
                svg.head(ax + 6, ay, "l", t["line"])

    by = cy + ch + 22
    svg.rect(x0, by, W - 2 * x0, 56, mix(t["card"], c, 0.08), mix(t["border"], c, 0.6), 1.5, 14)
    bw = text_width(fig["badge"], 12, True, spacing=1.8) + 24
    svg.rect(x0 + 16, by + 16, bw, 24, c, rx=12)
    svg.text(x0 + 16 + bw / 2, by + 32.5, fig["badge"], 12, t["on_accent"], bold=True, anchor="middle", spacing=1.8)
    svg.text(x0 + 16 + bw + 16, by + 34, fig["band"], 15.5, t["ink"], maxw=W - 2 * x0 - bw - 64)
    return svg


def assets(slug):
    """Published name -> (svg text, overflow list)."""
    out = {}
    for theme in THEMES:
        for kind, fn in (("trilogy", banner), ("how", figure)):
            s = fn(slug, theme)
            out[f"{kind}-{theme}.svg"] = (s.render(), s.overflow)
    return out


def asset_dir(slug):
    return f"docs/trilogy/{slug}"


# ---------------------------------------------------------------- README blocks
def picture(slug, kind, alt):
    d = asset_dir(slug)
    return "\n".join([
        "<picture>",
        f'  <source media="(prefers-color-scheme: dark)" srcset="{d}/{kind}-dark.svg">',
        f'  <img alt="{esc(alt)}" src="{d}/{kind}-light.svg" width="100%">',
        "</picture>"])


def trilogy_block(slug):
    me = PROJECTS[slug]
    alt = (f"The Ontology Trilogy, chapter {me['num']} of III. I Ontology Anything extracts, II Meta Ontology Lean "
           f"verifies, III auto-ontology-mcp serves. property_graph goes from I to II, checked mappings from II to "
           f"III, records, concepts and passages from I to III, and schemas and known keys flow back from III to I.")
    rows = []
    for s in ORDER:
        p = PROJECTS[s]
        name = f"**{p['name']}** (this repository)" if s == slug else f"[{p['name']}]({GH}{s})"
        rows.append(f"| {p['num']} | {name} | {p['does']} | {p['hands']} |")
    return "\n".join([
        "<!-- ontology-trilogy:start -->",
        "<!-- Generated by docs/trilogy/build.py of meta-ontology-lean. Change it there and run install again. -->",
        "## The Ontology Trilogy",
        "",
        picture(slug, "trilogy", alt),
        "",
        f"{me['name']} is chapter {me['num']} of the Ontology Trilogy: three open projects that take a group's raw "
        "data to knowledge an AI assistant can query and cite. Each works on its own, and each reads what the "
        "others write, so together they run as one loop.",
        "",
        "| | Project | What it does | Passes on |",
        "|:-:|---|---|---|",
    ] + rows + ["<!-- ontology-trilogy:end -->"])


def figure_block(slug):
    return "\n".join([
        "<!-- ontology-trilogy-figure:start -->",
        picture(slug, "how", FIGURES[slug]["alt"]),
        "<!-- ontology-trilogy-figure:end -->"])


def upsert(text, name, block, anchor, where):
    start, end = f"<!-- {name}:start -->", f"<!-- {name}:end -->"
    pat = re.compile(re.escape(start) + ".*?" + re.escape(end), re.S)
    if pat.search(text):
        return pat.sub(lambda _: block, text, count=1)
    m = re.search(r"^" + re.escape(anchor) + r"[ \t]*$", text, re.M)
    if not m:
        raise SystemExit(f"error: heading '{anchor}' not found in README")
    if where == "before":
        return text[:m.start()] + block + "\n\n" + text[m.start():]
    return text[:m.end()] + "\n\n" + block + text[m.end():]


def readme_text(text, slug):
    p = PROJECTS[slug]
    text = upsert(text, "ontology-trilogy", trilogy_block(slug), p["trilogy_before"], "before")
    return upsert(text, "ontology-trilogy-figure", figure_block(slug), p["figure_after"], "after")


def install(repo, slug):
    d = os.path.join(repo, asset_dir(slug))
    os.makedirs(d, exist_ok=True)
    for name, (svg, _) in assets(slug).items():
        with open(os.path.join(d, name), "w", encoding="utf-8", newline="\n") as f:
            f.write(svg)
    path = os.path.join(repo, "README.md")
    with open(path, encoding="utf-8") as f:
        old = f.read()
    new = readme_text(old, slug)
    if new != old:
        with open(path, "w", encoding="utf-8", newline="\n") as f:
            f.write(new)
    print(f"trilogy: installed {slug} into {repo} ({len(assets(slug))} figures, README {'updated' if new != old else 'unchanged'})")


def verify(repo, slug):
    errs = []
    for name, (svg, _) in assets(slug).items():
        p = os.path.join(repo, asset_dir(slug), name)
        if not os.path.exists(p):
            errs.append(f"missing {p}")
        elif open(p, encoding="utf-8").read() != svg:
            errs.append(f"stale {p}: run install again")
    text = open(os.path.join(repo, "README.md"), encoding="utf-8").read()
    for name in ("ontology-trilogy", "ontology-trilogy-figure"):
        if text.count(f"<!-- {name}:start -->") != 1 or text.count(f"<!-- {name}:end -->") != 1:
            errs.append(f"README needs exactly one {name} block")
    if not errs and readme_text(text, slug) != text:
        errs.append("README blocks are stale: run install again")
    if not errs:
        p = PROJECTS[slug]
        tri, fig = text.index("<!-- ontology-trilogy:start -->"), text.index("<!-- ontology-trilogy-figure:start -->")
        head = re.search(r"^" + re.escape(p["figure_after"]) + r"[ \t]*$", text, re.M)
        if not head or text[head.end():fig].strip():
            errs.append(f"the figure must follow '{p['figure_after']}' directly")
        nxt = re.search(r"^" + re.escape(p["trilogy_before"]) + r"[ \t]*$", text, re.M)
        if not nxt or text[text.index("<!-- ontology-trilogy:end -->"):nxt.start()].strip() != "<!-- ontology-trilogy:end -->":
            errs.append(f"the trilogy block must sit right before '{p['trilogy_before']}'")
        if tri > fig:
            errs.append("the trilogy block must come before the figure")
        for src in re.findall(r'(?:src|srcset)="([^"]+)"', text[tri:text.index("<!-- ontology-trilogy:end -->")] + text[fig:]):
            if src.startswith("docs/trilogy/") and not os.path.exists(os.path.join(repo, src)):
                errs.append(f"README points at a missing file {src}")
    for e in errs:
        print("verify:", e)
    if errs:
        sys.exit(1)
    print(f"verify: {slug} README blocks and {len(assets(slug))} figures are current")


# ---------------------------------------------------------------- lint and selftest
def lint():
    errs, n = [], 0
    for slug in ORDER:
        for name, (svg, overflow) in assets(slug).items():
            n += 1
            tag = f"{slug}/{name}"
            try:
                root = ET.fromstring(svg)
            except ET.ParseError as e:
                errs.append(f"{tag}: not well-formed XML ({e})")
                continue
            if root.tag != "{http://www.w3.org/2000/svg}svg":
                errs.append(f"{tag}: root is not <svg>")
            for el in root.iter():
                for k, v in el.attrib.items():
                    if k.endswith("href") or "url(" in v:
                        errs.append(f"{tag}: refers to {v}")
            if root.find("{http://www.w3.org/2000/svg}title") is None:
                errs.append(f"{tag}: no <title>")
            if re.search(r"<(script|foreignObject|image|style)\b", svg):
                errs.append(f"{tag}: uses an element GitHub may strip")
            errs += [f"{tag}: {o}" for o in overflow]
            if len(svg.encode()) > 60_000:
                errs.append(f"{tag}: {len(svg.encode())} bytes, over 60 kB")
    for e in errs:
        print("lint:", e)
    if errs:
        sys.exit(1)
    print(f"lint: {n} figures are valid SVG, self-contained, and every text fits its box")


SYNTHETIC = "# {name}\n\nIntro.\n\n## Highlights\n\n## Quick start\n\n## Why\n\n## How It Works\n\n## How it works\n\nBody.\n"


def selftest():
    base = os.environ.get("TRILOGY_PROJECTS", os.path.expanduser("~/preconquer/projects"))
    for slug in ORDER:
        src = os.path.join(base, slug)
        try:
            text = subprocess.run(["git", "-C", src, "show", "HEAD:README.md"], capture_output=True,
                                  text=True, check=True).stdout
            origin = f"{src} at HEAD"
        except (OSError, subprocess.CalledProcessError):
            text, origin = SYNTHETIC.format(name=PROJECTS[slug]["name"]), "a synthetic README"
        with tempfile.TemporaryDirectory() as d:
            with open(os.path.join(d, "README.md"), "w", encoding="utf-8") as f:
                f.write(text)
            install(d, slug)
            verify(d, slug)
            once = open(os.path.join(d, "README.md"), encoding="utf-8").read()
            install(d, slug)
            twice = open(os.path.join(d, "README.md"), encoding="utf-8").read()
            if once != twice:
                sys.exit(f"selftest: a second install changed the README of {slug}")
            stripped = re.sub(r"<!-- ontology-trilogy(-figure)?:start -->.*?<!-- ontology-trilogy(-figure)?:end -->\n*",
                              "", once, flags=re.S)
            if "ontology-trilogy" not in text and stripped != text:
                sys.exit(f"selftest: install changed {slug} README text outside its blocks")
            print(f"selftest: {slug} ok on {origin}")
    print("selftest: all three READMEs take the blocks once, in place, and a second install changes nothing")


def render(outdir):
    exe = shutil.which("resvg")
    if not exe:
        sys.exit("render: resvg is not installed")
    os.makedirs(outdir, exist_ok=True)
    for slug in ORDER:
        for name, (svg, _) in assets(slug).items():
            src = os.path.join(outdir, f"{slug}-{name}")
            with open(src, "w", encoding="utf-8") as f:
                f.write(svg)
            subprocess.run([exe, "--zoom", "1", src, src[:-4] + ".png"], check=True)
    print(f"render: PNG previews in {outdir}")


def main(argv):
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd in ("install", "verify") and len(argv) == 4 and argv[3] in PROJECTS:
        (install if cmd == "install" else verify)(argv[2], argv[3])
    elif cmd == "lint" and len(argv) == 2:
        lint()
    elif cmd == "selftest" and len(argv) == 2:
        selftest()
    elif cmd == "render" and len(argv) == 3:
        render(argv[2])
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)

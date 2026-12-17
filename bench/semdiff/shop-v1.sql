CREATE TABLE customer (
  id INTEGER PRIMARY KEY,
  email VARCHAR(200) NOT NULL,
  tier VARCHAR(10) CHECK (tier IN ('gold', 'silver')),
  UNIQUE (email)
);
CREATE TABLE purchase (
  id INTEGER PRIMARY KEY,
  buyer INTEGER REFERENCES customer(id)
);

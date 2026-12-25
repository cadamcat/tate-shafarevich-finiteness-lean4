-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Trop.Attr
public import OAI.NumberTheory.RankCircuits.Trop.Dag
public import OAI.NumberTheory.RankCircuits.Trop.Canon
public import OAI.NumberTheory.RankCircuits.Trop.NatChain

/-!
Surface language parser. We use canonicalization on atomic field terms and
an operation DAG keyed by variable ids on composite terms, with checks that
operations match the field structure.
-/











































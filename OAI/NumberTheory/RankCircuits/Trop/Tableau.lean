-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module


/-!
A small incremental sparse LP solver.

Homogeneous equations, initially one basic variable (slack) per row.
Bounds through or strengthening zero. Dual-simplex-like repair using
least-index pivots. Integer sparse tableau rows serve as certificates;
when the violated equation cannot pivot, all its nonzero terms are forced
to have the same sign (or be zero) by bounds.
-/








-- For very short input rows.


























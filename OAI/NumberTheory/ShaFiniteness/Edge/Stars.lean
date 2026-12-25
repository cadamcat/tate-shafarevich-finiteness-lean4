-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Round
public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface
public import OAI.NumberTheory.ShaFiniteness.Tensor.BlockIndep
public import OAI.NumberTheory.ShaFiniteness.Flags.Chamber
public import OAI.NumberTheory.ShaFiniteness.Ops.Cash

/-!
# Stars over a tensor model

In the edge proof we will use a family of stars, one per cell, whose points
are indexed by the small alphabet `Γ`. Pricing then gives a much bigger star.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

/-- Price a ray family, picking a cellwise endpoint according to each codeword. -/
def star (T : TensorModel s) (code : V → ι → p.Γ) (x : V → Option p.Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

/-- Single-register input to thermal packing; rays are already normalized.
`none` means the root. -/
structure Stars (T : TensorModel s) (p : Param) (ι : Type) where
  code : V → ι → p.Γ
  x : V → Option p.Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (star T code x none) (star T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

lemma cashLaw (T : TensorModel s) : CashLaw w Set.univ T.phi where
  pos := s.w_pos
  sum_one := s.w_sum
  sup_mem _ _ _ _ := trivial
  shift_mem _ _ _ := trivial
  mono _ _ _ _ := fun h => T.law.mono h
  cash {_} _ := T.law.cash _
  trace {_} _ := T.law.trace _

namespace Bnd
variable {r d d' : ℝ}

/-- The price preserves exponential bounds (via call prices). -/
lemma phi (T : TensorModel s) (hr : 0 < r)
    {x y : V → s.X} (h : ∀ v, Bnd (x v) (y v) r d) :
    Bnd (T.phi x) (T.phi y) r d := by
  have k := Bill.sum fun v => (h v).bill.scale (s.w_pos v).le
  rw [← Finset.sum_mul, s.w_sum, one_mul] at k
  refine (bill_iff hr).mpr (k.mono (tent_meas ..) (tent_nonneg _ _ _ _) fun u => ?_)
  have g := (cashLaw T).call_le (x := x) (y := y) (fun _ => trivial) (fun _ => trivial)
    (fun _ => r*u+d)
  rw [← Finset.sum_mul, s.w_sum, one_mul] at g
  refine (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable {x y x' y' : s.X}

/-- Product rule for exponential bounds. -/
lemma add {A D : Set ℕ} (h : Bnd x y r d) (k : Bnd x' y' r d') (hd : Disjoint A D)
    (hx : T.block.On A x) (hy : T.block.On A y)
    (hx' : T.block.On D x') (hy' : T.block.On D y') :
    Bnd (cadd x x') (cadd y y') r (d+d') := by
  refine ⟨h.pos, ?_⟩
  rw [T.block.displ_add hd hx hx' hy hy', add_div]
  exact h.moment.conv k.moment

lemma act (h : Bnd x y r d) (g : Gate) : Bnd (s.meter.act g x) (s.meter.act g y) r d :=
  ⟨h.pos, by rw [displ_gateAct]; exact h.moment⟩

end Bnd

namespace Stars
variable (D : Stars T p ι)

abbrev ray := star T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, star, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

/-- Rounded rays for thermal packing. -/
def probe (l) := mesh p (D.ray l)

lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

lemma cap (l) : InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _

lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, star, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 := 2 * (1 / Param.P p ^ 2000 + 2 * δ p)
                                                        let q4 : ℝ := Nat.cast (Param.r p)
                                                        let q5 := Real.log q4
                                                        have q6 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q5
                                                        let q7 := q4 ^ 100
                                                        let q8 := q7 ^ 2000
                                                        let q9 := Real.log q8
                                                        let q10 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9
                                                        let q11 := q8⁻¹
                                                        let q12 := Real.log q11
                                                        let q13 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12
                                                        let q14 := q10 + q13
                                                        let q15 := Real.log q7
                                                        let q16 := HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q15
                                                        let q17 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q16
                                                        have q18 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeft _ _ _ q14 _ q6)
                                                        let q19 : ℝ := Nat.cast p.t
                                                        let q20 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q19
                                                        let q21 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q20
                                                        let q22 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21
                                                        let q23 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q22
                                                        let q24 := q7 ^ 3000
                                                        let q25 := Real.log q24
                                                        let q26 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                                        let q27 := q24⁻¹
                                                        let q28 := Real.log q27
                                                        let q29 := q26 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
                                                        let q30 := HeckeWeil.Money.NormLemma.qp 1 0 * q27
                                                        let q31 := Real.log q30
                                                        let q32 := q11 + q30
                                                        let q33 := Real.log q32
                                                        let q34 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q33
                                                        let q35 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31 + q34
                                                        let q36 := q29 + q35
                                                        let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q19)
                                                        let q38 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37
                                                        let q39 := q38 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q40 := Real.log q20
                                                        let q41 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q40
                                                        let q42 := Real.log q19
                                                        let q43 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q42
                                                        let q44 := q43 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                        let q45 := q41 + q44
                                                        let q46 := q39 + q45
                                                        let q47 := q36 + q46
                                                        have q48 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q18)
                                                        let q49 := HeckeWeil.Money.scale 0 q5
                                                        let q50 := q49 + q14
                                                        let q51 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q5
                                                        let q52 := q51 + q14
                                                        let q53 := q17 + q52
                                                        let q54 := q23 + q53
                                                        have q55 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 100
                                                          (q23 + (q17 + q50) + q47) (q54 + q47) q5 q48
                                                        have q56 := HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q15
                                                        have q57 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q56
                                                        have q58 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q50 _ q57)
                                                        have q59 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
                                                        have q60 := HeckeWeil.Money.payLe _ _ _ _ _ _ q55 (HeckeWeil.Money.payLeft _ _ _ q47 _ q58) q59
                                                        let q61 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040000 q15
                                                        have q62 := HeckeWeil.Money.payRight _ _ _ q61 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q14 q49 q9
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q10 q13 q9
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9)))
                                                        have q63 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q62)
                                                        have q64 := HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q15
                                                        have q65 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q64
                                                        let q66 := HeckeWeil.Money.scale 0 q9
                                                        let q67 := q49 + (q66 + q13)
                                                        have q68 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q67 _ q65)
                                                        let q69 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999545130948842104718349968627261658161018306560000 q15
                                                        have q70 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2000
                                                          (q23 + (q61 + q67) + q47) (q23 + (q69 + q67) + q47) q15 (HeckeWeil.Money.payLeft _ _ _ q47 _ q68)
                                                        have q71 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 2000)
                                                        have q72 := HeckeWeil.Money.stepLL _ _ _ q60 (HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q70 q71)
                                                        have q73 := HeckeWeil.Money.payRight _ _ _ q69 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q14 q49 q9
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q66 q10 q13 q9
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q9)))
                                                        have q74 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q73)
                                                        have q75 := HeckeWeil.Money.payRight _ _ _ q69 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q14 _ q49 q12
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13 _ q10 q12
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12)))
                                                        have q76 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q23 _ q75)
                                                        have q77 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q74) q76 (@HeckeWeil.Money.flipEq q12 _ (@Real.log_inv q8))
                                                        have q78 := HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q15
                                                        have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q78
                                                        let q80 := q10 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q12
                                                        let q81 := q49 + q80
                                                        have q82 := HeckeWeil.Money.payRight _ _ _ q23 _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q79)
                                                        let q83 := q17 + q81
                                                        let q84 := q23 + q83
                                                        have q85 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 3000
                                                          (q84 + q47) (q23 + (q69 + q81) + q47) q15 (HeckeWeil.Money.payLeft _ _ _ q47 _ q82)
                                                        have q86 := HeckeWeil.Money.payLeft _ _ _ q46 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29 _ q35 q25
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26 _ _ q25
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25)))
                                                        have q87 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 3000)
                                                        have q88 := HeckeWeil.Money.payLe _ _ _ _ _ _ q85 (HeckeWeil.Money.payRight _ _ _ q84 _ q86) q87
                                                        have q89 := HeckeWeil.Money.stepLL _ _ _ q72 (HeckeWeil.Money.stepLL _ _ _ q77 q88)
                                                        have q90 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
                                                        have q91 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q25) _ q90
                                                        have q92 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q91)
                                                        have q93 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                                        let q94 := HeckeWeil.Money.scale 0 q28
                                                        have q95 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q93)
                                                        have q96 := HeckeWeil.Money.payRight _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q95)
                                                        have q97 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q84 _ q92) (HeckeWeil.Money.payNeg _ _ _ _ q96) (@HeckeWeil.Money.weakenEq q28 _ (@Real.log_inv q24))
                                                        have q98 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                        have q99 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
                                                        have q100 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q99)
                                                        let q101 := q26 + q94
                                                        let q102 := q101 + q35
                                                        let q103 := q102 + q46
                                                        let q104 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q22
                                                        let q105 := q104 + q83
                                                        let q106 := q105 + q103
                                                        have q107 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q106
                                                          (q84 + q103) 1 (HeckeWeil.Money.payLeft _ _ _ q103 _ q100)
                                                        have q108 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                        have q109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q108
                                                        have q110 := HeckeWeil.Money.payLeft _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q109)
                                                        have q111 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q106
                                                          (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q22 + q83 + q103)
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q103 _ q110)
                                                        have q112 := HeckeWeil.Money.payLe _ _ _ _ _ _ q107 q111 (@HeckeWeil.Money.flipEq _ _
                                                          (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                        have q113 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q44 _ q41 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q43 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        have q114 := HeckeWeil.Money.payRight _ _ _ q105 _ (HeckeWeil.Money.payRight _ _ _ q102 _ q113)
                                                        have q115 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q103 _ q110) q114 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                        have q116 := HeckeWeil.Money.payRight _ _ _ q104 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q17 _ q81 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q16 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        let q117 := q41 + (q43 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                        let q118 := q39 + q117
                                                        let q119 := q102 + q118
                                                        have q120 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q119 _ q116)
                                                          (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                        have q121 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q20
                                                        have q122 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q121
                                                        have q123 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q122
                                                        let q124 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q16
                                                        let q125 := q124 + q81
                                                        have q126 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q123)
                                                        have q127 := HeckeWeil.Money.payRight _ _ _ q102 _
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q39 _ q117 q37
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q38 _ _ q37
                                                          (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37)))
                                                        let q128 := HeckeWeil.Money.scale 0 q20
                                                        let q129 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q125
                                                        have q130 := HeckeWeil.Money.NormLemma.ticomm q19 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q131 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                        have q132 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q130 q131)
                                                        have q133 := HeckeWeil.Money.payLe _ _ _ _ _ _ q126 (HeckeWeil.Money.payRight _ _ _ q129 _ q127) q132
                                                        have q134 := HeckeWeil.Money.stepLL _ _ _ q115 (HeckeWeil.Money.stepLL _ _ _ q120 q133)
                                                        have q135 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q97 q112) q134
                                                        let q136 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 q37
                                                        let q137 := q136 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q138 := q137 + q117
                                                        have q139 := HeckeWeil.Money.payLeft _ _ _ q138 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q35 q101 q31
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q34 q31
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31)))
                                                        have q140 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q141 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q140)
                                                        let q142 := HeckeWeil.Money.scale 0 q31
                                                        let q143 := q142 + q34
                                                        have q144 := HeckeWeil.Money.payLeft _ _ _ (q101 + q143 + q138) _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q141)
                                                        let q145 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999849227688864670585608647978939132140868075520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q125
                                                        have q146 := HeckeWeil.Money.payRight _ _ _ q145 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q138 q28
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q101 q29 q143 q28
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q94 _ q26 q28 q90)))
                                                        have q147 := HeckeWeil.Money.DB.rpPos _ q19 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                        have q148 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q19)
                                                        have q149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q148
                                                        have q150 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q149
                                                        have q151 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q150
                                                        have q152 := HeckeWeil.Money.Translate.yes _ _ q151 (Param.r_eq p)
                                                        have q153 := HeckeWeil.Money.stepTL _ _ _ q147 (HeckeWeil.Money.flipEq _ _ q152)
                                                        have q154 := HeckeWeil.Money.DB.evenPos _ 3000 (HeckeWeil.Money.DB.evenPos _ 100 q153)
                                                        have q155 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q24) q154
                                                        have q156 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q27) q155
                                                        have q157 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q156)
                                                        have q158 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q129 _ q139) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q144 q146) q157
                                                        have q159 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q160 := HeckeWeil.Money.scale 0 q42 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                        let q161 := q41 + q160
                                                        have q162 := HeckeWeil.Money.payLeft _ _ _ q161 _ (HeckeWeil.Money.payRight _ _ _ q136 _ q159)
                                                        let q163 := q29 + q143
                                                        have q164 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q162)
                                                        have q165 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q42
                                                        have q166 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q165
                                                        have q167 := HeckeWeil.Money.payRight _ _ _ q137 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q166)
                                                        have q168 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q167)
                                                        have q169 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q40
                                                        let q170 := q136 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        have q171 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payLeft _ _ _ q160 _ q169)
                                                        have q172 := HeckeWeil.Money.payRight _ _ _ q145 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q171)
                                                        have q181 := fun (q173 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q174 : HeckeWeil.Money.scale 10000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q176 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                          (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q173 :); have q177 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                          (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 0 48045692 _))) q174 :); have q180 := (fun (q175 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q178 := (HeckeWeil.Money.stepLT _ _ _
                                                          (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 138630000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q175) q177 :);
                                                          (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q176 q178) :) :); (HeckeWeil.Money.refuteLe _ _ q180 :)
                                                        have q182 := HeckeWeil.Money.protectCut _ q181 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                        have q183 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                        have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                        have q185 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q184
                                                        have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ q185 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                        have q187 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q186
                                                        have q188 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q187) (HeckeWeil.Money.NormLemma.rr q19)
                                                        have q189 := HeckeWeil.Money.Translate.yes _ _ q188 (Param.t_big p)
                                                        have q190 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q189
                                                        have q191 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q182 q190)
                                                        have q192 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q164 q168) q172 (HeckeWeil.Money.flipEq _ _ q191)
                                                        have q193 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q194 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q193)
                                                        let q195 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q40
                                                        let q196 := q195 + q160
                                                        let q197 := q163 + (q170 + q196)
                                                        have q198 := HeckeWeil.Money.payLeft _ _ _ q197 _ (HeckeWeil.Money.payLeft _ _ _ q125 _ q194)
                                                        let q199 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128
                                                        let q200 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q199 + q125 + q197
                                                        have q201 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q200
                                                          (q145 + q197) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q198
                                                        have q202 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                        have q203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q202
                                                        have q204 := HeckeWeil.Money.payLeft _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q199 _ q203)
                                                        let q205 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q199
                                                        let q206 := q205 + q125
                                                        have q207 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q200
                                                          (q206 + q197) 1 (HeckeWeil.Money.payLeft _ _ _ q197 _ q204)
                                                        have q208 := HeckeWeil.Money.payLt _ _ _ _ _ _ q201 q207 HeckeWeil.Money.LogConst.upper
                                                        have q209 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                        have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q42) _ q209
                                                        have q211 := HeckeWeil.Money.payRight _ _ _ q170 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q210)
                                                        have q212 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q163 _ q211)
                                                        have q213 := HeckeWeil.Money.payRight _ _ _ q163 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q170 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q44 q195 q42 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q43 _ q42 q165)))
                                                        have q214 := HeckeWeil.Money.payLe _ _ _ _ _ _ q212 (HeckeWeil.Money.payRight _ _ _ q206 _ q213) (@HeckeWeil.Money.DB.logPosLe _ q19 (@Real.exp_pos _) q189)
                                                        have q215 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37
                                                        have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q215
                                                        let q217 := q195 + q44
                                                        have q218 := HeckeWeil.Money.payRight _ _ _ q163 _ (HeckeWeil.Money.payLeft _ _ _ q217 _ q216)
                                                        let q219 := q38 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q220 := q163 + (q219 + q217)
                                                        have q221 := HeckeWeil.Money.payLeft _ _ _ q220 _
                                                          (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q125 _ q205 q5
                                                          (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q81 _ q124 q5
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q49 q51 q80 q5 q6)))
                                                        have q222 := HeckeWeil.Money.DB.logPosLe _ _ q147 (HeckeWeil.Money.flipEq _ _ q152)
                                                        have q223 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q206 _ q218) q221 q222
                                                        have q224 := HeckeWeil.Money.stepTL _ _ _ q208 (HeckeWeil.Money.stepLL _ _ _ q214 q223)
                                                        have q225 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q158 q192) q224
                                                        have q226 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q20
                                                        have q227 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q226
                                                        have q228 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
                                                        let q229 := q124 + (q51 + q80)
                                                        have q230 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q228)
                                                        have q231 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 _) q230
                                                          (HeckeWeil.Money.DB.mulPP _ _ q182 q190)
                                                        let q232 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q20
                                                        let q233 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q232
                                                        let q234 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q233 + q229
                                                        have q235 := HeckeWeil.Money.payRight _ _ _ q234 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q163 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q217 q219 q40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q41 q195 q44 q40 q169)))
                                                        have q236 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                        have q237 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q236
                                                        have q238 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q233 _ q237)
                                                        have q239 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q235 (HeckeWeil.Money.payLeft _ _ _ q220 _ q238)
                                                        have q240 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 75482795759870253719299608918944551738015744
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q241 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q232 _ q240)
                                                        have q242 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q241)
                                                        let q243 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q232) + q229 + q220
                                                        have q244 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q243
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q233 + q229 + q220) (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) q242
                                                        have q245 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 (HeckeWeil.Money.payNeg _ _ _ _ q244)
                                                        let q246 := q219 + q45
                                                        let q247 := q163 + q246
                                                        let q248 := q40 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q249 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q234 + q247) q243 q248 q245
                                                        have q250 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 1733 q20
                                                        have q251 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q250
                                                        have q252 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q251
                                                        have q253 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q252)
                                                        have q254 := HeckeWeil.Money.payLe _ _ _ _ _ _ q249 q253 (@HeckeWeil.Money.Bridge.tangent _ q20 q40 (@HeckeWeil.Money.Bridge.right q20) 128 (HeckeWeil.Money.DB.mulPP _ _ q182 q190))
                                                        have q255 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q256 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q255)
                                                        let q257 := q124 + q52
                                                        have q258 := HeckeWeil.Money.payLeft _ _ _ q247 _ (HeckeWeil.Money.payLeft _ _ _ q257 _ q256)
                                                        let q259 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21) + q257
                                                        let q260 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q21)
                                                        let q261 := q260 + q257
                                                        have q262 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                                          (q259 + q247) (q261 + q247) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q258
                                                        have q263 := HeckeWeil.Money.payRight _ _ _ q51 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13 _ q10 q12
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q12))
                                                        have q264 := HeckeWeil.Money.payRight _ _ _ q260 _ (HeckeWeil.Money.payRight _ _ _ q124 _ q263)
                                                        have q265 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q262 (HeckeWeil.Money.payLeft _ _ _ q247 _ q264)
                                                        have q266 := HeckeWeil.Money.payLeft _ _ _ q246 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q143 _ q29 q33
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q34 _ q142 q33
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q33)))
                                                        let q268 := HeckeWeil.Money.scale 100 q5
                                                        let q269 := q7 ^ 1000
                                                        let q270 := Real.log q269
                                                        let q271 := Real.log q269⁻¹
                                                        let q272 := HeckeWeil.Money.scale 2000 q15
                                                        let q273 := -q9
                                                        let q274 := HeckeWeil.Money.NormLemma.qp 1 0 * q32
                                                        let q275 := Real.log q274
                                                        let q276 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q33
                                                        let q277 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q12
                                                        have q298 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q5
                                                        let q299 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q270
                                                        let q300 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q271
                                                        let q301 := q299 + q300
                                                        let q302 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q15
                                                        let q303 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q302
                                                        have q304 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payLeft _ _ _ q301 _ q298)
                                                        let q305 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q20
                                                        let q306 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q305
                                                        let q307 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q306
                                                        let q308 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q9
                                                        let q309 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q12
                                                        let q310 := q308 + q309
                                                        let q311 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q275
                                                        let q312 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33
                                                        let q313 := q311 + q312
                                                        let q314 := q310 + q313
                                                        let q315 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q37
                                                        let q316 := q315 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q317 := q316 + q45
                                                        let q318 := q314 + q317
                                                        have q319 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q304)
                                                        let q320 := q49 + q301
                                                        let q321 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q5
                                                        let q322 := q321 + q301
                                                        let q323 := q303 + q322
                                                        let q324 := q307 + q323
                                                        have q325 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 100
                                                          (q307 + (q303 + q320) + q318) (q324 + q318) q5 q319
                                                        have q326 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q15
                                                        have q327 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q326
                                                        have q328 := HeckeWeil.Money.payRight _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q320 _ q327)
                                                        let q330 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q15
                                                        have q331 := HeckeWeil.Money.payRight _ _ _ q330 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q301 q49 q270
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q299 q300 q270
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q270)))
                                                        have q332 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q331)
                                                        have q333 := HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q15
                                                        have q334 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q333
                                                        let q335 := HeckeWeil.Money.scale 0 q270
                                                        let q336 := q49 + (q335 + q300)
                                                        have q337 := HeckeWeil.Money.payRight _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q336 _ q334)
                                                        let q338 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q15
                                                        have q339 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1000
                                                          (q307 + (q330 + q336) + q318) (q307 + (q338 + q336) + q318) q15 (HeckeWeil.Money.payLeft _ _ _ q318 _ q337)
                                                        have q341 := HeckeWeil.Money.payRight _ _ _ q338 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q301 q49 q270
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q335 q299 q300 q270
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q270)))
                                                        have q342 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q341)
                                                        have q343 := HeckeWeil.Money.payRight _ _ _ q338 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q301 _ q49 q271
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q300 _ q299 q271
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q271)))
                                                        have q344 := HeckeWeil.Money.payLeft _ _ _ q318 _ (HeckeWeil.Money.payRight _ _ _ q307 _ q343)
                                                        have q346 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q15
                                                        have q347 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q346
                                                        let q348 := q49 + (q299 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q271)
                                                        have q349 := HeckeWeil.Money.payRight _ _ _ q307 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q347)
                                                        let q350 := q303 + q348
                                                        let q351 := q307 + q350
                                                        have q352 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2000
                                                          (q351 + q318) (q307 + (q338 + q348) + q318) q15 (HeckeWeil.Money.payLeft _ _ _ q318 _ q349)
                                                        have q353 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q9
                                                        have q354 := HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q310
                                                          (q10 + q309) q313 q9 (HeckeWeil.Money.payLeft _ _ _ q309 _ q353)
                                                        have q355 := HeckeWeil.Money.payRight _ _ _ q351 _ (HeckeWeil.Money.payLeft _ _ _ q317 _ q354)
                                                        have q358 := HeckeWeil.Money.payLeft _ _ _ q317 _
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q313 q12
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q309 q10 q12
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q12)))
                                                        let q359 := HeckeWeil.Money.scale 0 q12
                                                        have q360 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payLeft _ _ _ q359 _ q353)
                                                        have q361 := HeckeWeil.Money.payRight _ _ _ q351 _ (HeckeWeil.Money.payLeft _ _ _ q317 _ q360)
                                                        let q363 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q306
                                                        let q364 := q363 + q350
                                                        let q365 := q308 + q359
                                                        let q366 := q365 + q313
                                                        let q367 := q366 + q317
                                                        let q368 := q364 + q367
                                                        have q369 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q368
                                                          (q351 + q367) 1 (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q351 _ _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q307 q350 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q306 _ q99)))
                                                        have q370 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q368
                                                          (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q306 + q350 + q367)
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q364 _ q367 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q363 _ q350 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q306 _ q109)))
                                                        have q372 := HeckeWeil.Money.payRight _ _ _ q366 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q117 q316 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q44 _ q41 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q43 _ q209)))
                                                        have q374 := HeckeWeil.Money.payRight _ _ _ q363 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q303 _ q348 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q302 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        let q375 := q366 + (q316 + q117)
                                                        have q377 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q20
                                                        have q378 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q377
                                                        have q379 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q378
                                                        let q380 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q302
                                                        let q381 := q380 + q348
                                                        have q382 := HeckeWeil.Money.payLeft _ _ _ q375 _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q379)
                                                        have q383 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q37
                                                        have q384 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q383
                                                        have q385 := HeckeWeil.Money.payRight _ _ _ q366 _ (HeckeWeil.Money.payLeft _ _ _ q117 _ q384)
                                                        let q386 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q381
                                                        have q390 := HeckeWeil.Money.payLeft _ _ _ q118 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q313 q365 q275
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q311 q312 q275
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q275)))
                                                        have q391 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q392 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q391)
                                                        let q393 := HeckeWeil.Money.scale 0 q275
                                                        have q394 := HeckeWeil.Money.payLeft _ _ _ (q365 + (q393 + q312) + q118) _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q392)
                                                        have q395 := HeckeWeil.Money.payLeft _ _ _ q118 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q365 q33
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q312 q34 q393 q33
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33)))
                                                        let q396 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q381
                                                        have q397 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q394 (HeckeWeil.Money.payRight _ _ _ q396 _ q395)
                                                        have q399 := HeckeWeil.Money.payLeft _ _ _ q161 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ q159)
                                                        let q400 := q365 + (q393 + q34)
                                                        have q401 := HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 (q219 + q161) (q39 + q161) q400 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) q399
                                                        have q402 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q396 _ q401) (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q396 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q118 q400 q42 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q161 q117 q39 q42
                                                          (HeckeWeil.Money.payRight _ _ _ q41 _ q166))))
                                                        have q404 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q405 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q404)
                                                        let q406 := q400 + (q219 + q196)
                                                        have q407 := HeckeWeil.Money.payLeft _ _ _ q406 _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q405)
                                                        let q408 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128
                                                        let q409 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q408 + q381 + q406
                                                        have q410 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q409
                                                          (q396 + q406) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q407
                                                        let q411 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q408
                                                        let q412 := q411 + q381
                                                        have q413 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q409
                                                          (q412 + q406) 1 (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q406 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q381 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q408 _ q203)))
                                                        have q414 := HeckeWeil.Money.payRight _ _ _ q400 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q217 q219 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q44 q195 q42 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q43 _ q42 q165)))
                                                        have q416 := HeckeWeil.Money.payRight _ _ _ q412 _
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 _ _ q400 q37
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 _ q219 q217 q37
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q315 q38 _ q37 q383)))
                                                        let q417 := q315 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q418 := q417 + q217
                                                        let q419 := q400 + q418
                                                        have q420 := HeckeWeil.Money.payLeft _ _ _ q419 _
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q381 _ q411 q5
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q348 _ q380 q5
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q49 q321 _ q5 q298)))
                                                        have q424 := HeckeWeil.Money.payRight _ _ _ q321 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q300 _ q299 q271
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q271))
                                                        have q425 := HeckeWeil.Money.payRight _ _ _ q411 _ (HeckeWeil.Money.payRight _ _ _ q380 _ q424)
                                                        have q426 := HeckeWeil.Money.payLeft _ _ _ q418 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q365 q275
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q393 q311 q34 q275
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q275)))
                                                        let q427 := q380 + q322
                                                        have q428 := HeckeWeil.Money.payRight _ _ _ (q411 + q427) _ q426
                                                        have q430 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 q20
                                                        have q431 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q430
                                                        have q432 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q431
                                                        let q433 := q365 + (q311 + q34)
                                                        let q434 := q433 + q418
                                                        have q435 := HeckeWeil.Money.payLeft _ _ _ q434 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q432)
                                                        let q437 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 q20
                                                        let q438 := HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q437
                                                        let q439 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q438 + q427
                                                        have q440 := HeckeWeil.Money.payRight _ _ _ q439 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q418 q433 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q217 q417 q40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q41 q195 q44 q40 q169)))
                                                        have q441 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q440 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q439 _ q434 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q427 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q438 _ q237)))
                                                        have q442 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 75482795759870253719299608918944551738015744
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q443 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q437 _ q442)
                                                        have q444 := HeckeWeil.Money.payLeft _ _ _ q434 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q443)
                                                        let q445 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q437) + q427 + q434
                                                        have q446 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q445
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q438 + q427 + q434) (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) q444
                                                        have q447 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q441 (HeckeWeil.Money.payNeg _ _ _ _ q446)
                                                        let q448 := q417 + q45
                                                        let q449 := q433 + q448
                                                        have q450 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q439 + q449) q445 q248 q447
                                                        have q451 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 1733 q20
                                                        have q452 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q451
                                                        have q453 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q452
                                                        have q454 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q453)
                                                        have q455 := HeckeWeil.Money.payLeft _ _ _ q448 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q313 _ q365 q33
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q312 q34 q311 q33
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33)))
                                                        let q456 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q305) + q427
                                                        have q457 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q458 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q457)
                                                        let q459 := q366 + q448
                                                        have q460 := HeckeWeil.Money.payLeft _ _ _ q459 _ (HeckeWeil.Money.payLeft _ _ _ q427 _ q458)
                                                        let q461 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q305)
                                                        let q462 := q461 + q427
                                                        have q463 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1
                                                          (q456 + q459) (q462 + q459) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q460
                                                        have q464 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q12
                                                        have q465 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q308 _ q464)
                                                        have q466 := HeckeWeil.Money.payRight _ _ _ q462 _ (HeckeWeil.Money.payLeft _ _ _ q448 _ q465)
                                                        have q468 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                                                        have q469 := HeckeWeil.Money.payLeft _ _ _ q322 _ (HeckeWeil.Money.payLeft _ _ _ q302 _ q468)
                                                        let q470 := q314 + q448
                                                        have q471 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payRight _ _ _ q461 _ q469)
                                                        have q472 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q473 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q305 _ q472)
                                                        have q474 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payLeft _ _ _ q323 _ q473)
                                                        have q475 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q461 + q323 + q470) (q324 + q470) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q474
                                                        have q476 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q315 _ q159)
                                                        have q477 := HeckeWeil.Money.payRight _ _ _ q324 _ (HeckeWeil.Money.payRight _ _ _ q314 _ q476)
                                                        have q478 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q486 := fun (q267 : q15 = q268 → q270 = HeckeWeil.Money.scale 1000 q15 → q271 = -q270 → q9 = q272 → q12 = q273 → q37 = q20 → q275 = q276 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q37 ≤ q5 → q271 < q275 → 0 < q20 → q33 < q277 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          (q278 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q248 ≤ q20) (q279 : q40 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q42) (q280 : 0 < q20)
                                                          (q281 : q271 < q275) (q282 : q275 = q276) (q283 : q37 ≤ q5) (q284 : q37 = q20) (q285 : Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q286 : HeckeWeil.Money.scale 10000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q287 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) (q288 : Real.log 1 = 0) (q289 : Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          (q290 : HeckeWeil.Money.scale 1
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                          (q291 : q12 = q273) (q292 : q9 = q272) (q293 : q271 = -q270) (q294 : q270 = HeckeWeil.Money.scale 1000 q15) (q295 : q15 = q268) (q296 : @LT.lt ℝ _ 0 1) =>
                                                          have q329 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q325 (HeckeWeil.Money.payLeft _ _ _ q318 _ q328) (HeckeWeil.Money.flipEq _ _ q295) :);
                                                          have q340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q332 q339 (HeckeWeil.Money.weakenEq _ _ q294) :); have q345 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (HeckeWeil.Money.payNeg _ _ _ _ q342) q344 (@HeckeWeil.Money.flipEq q271 _ q293) :); have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q355 (HeckeWeil.Money.flipEq _ _ q292) :);
                                                          have q357 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q329 q340) (HeckeWeil.Money.stepLL _ _ _ q345 q356) :); have q362 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (HeckeWeil.Money.payRight _ _ _ q351 _ q358) (HeckeWeil.Money.payNeg _ _ _ _ q361) (HeckeWeil.Money.weakenEq _ _ q291) :); have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q369 q370
                                                          (@HeckeWeil.Money.flipEq _ _ q290) :); have q373 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q364 _ q367 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q363 _ q350 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q306 _ q109)))
                                                          (HeckeWeil.Money.payRight _ _ _ q364 _ q372) (@HeckeWeil.Money.flipEq _ _ q289) :); have q376 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q375 _ q374) (HeckeWeil.Money.flipEq _ _ q288) :);
                                                          have q387 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 (HeckeWeil.Money.payRight _ _ _ q386 _ q385) (HeckeWeil.Money.flipEq _ _ q284) :);
                                                          have q388 := (HeckeWeil.Money.stepLL _ _ _ q373 (HeckeWeil.Money.stepLL _ _ _ q376 q387) :); have q389 := (HeckeWeil.Money.stepLL _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q362 q371) q388 :); have q398 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q386 _ q390) q397
                                                          (HeckeWeil.Money.weakenEq _ _ q282) :); have q403 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q402 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q396 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q400 q40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q161 q196 q219 q40
                                                          (HeckeWeil.Money.payLeft _ _ _ q160 _ q169)))) (@HeckeWeil.Money.flipEq q40 _ q279) :); have q415 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q406 q412 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q400 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q196 q219 _ (HeckeWeil.Money.payRight _ _ _ q195 _ q210))))
                                                          (HeckeWeil.Money.payRight _ _ _ q412 _ q414) q285 :); have q421 := (HeckeWeil.Money.stepLL _ _ _ q415 (HeckeWeil.Money.payLe _ _ _ _ _ _ q416 q420 q283) :);
                                                          have q422 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q410 q413 q286) q421 :); have q423 := (HeckeWeil.Money.stepLT _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q398 q403) q422 :); have q429 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q425) q428 q281 :);
                                                          have q436 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 _) q435 q280 :);
                                                          have q485 := (fun (q297 : q33 < q277) => have q467 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q456 _ q455)
                                                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ q463 q466) q297 :); have q479 := (q267 q295 q294 q293 q292 q291 q284 q282 q287 q283 q281 q280 q297 :);
                                                          have q480 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _
                                                          (HeckeWeil.Money.Bridge.dyadic _ _ _ q478 2) q296 q479 :); have q481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q471 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q475 q477) q480 :);
                                                          have q482 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q450 q454 q278) (HeckeWeil.Money.stepTL _ _ _ q467 q481) :); have q483 := (HeckeWeil.Money.stepTT _ _ _
                                                          (HeckeWeil.Money.stepTT _ _ _ q429 q436) q482 :); have q484 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q357 q389) (HeckeWeil.Money.stepTT _ _ _ q423 q483) :);
                                                          (HeckeWeil.Money.crash _ q484 :) :); (HeckeWeil.Money.refuteLt _ _ q485 :)
                                                        let q500 := HeckeWeil.Money.scale 8862 q270
                                                        have q501 := HeckeWeil.Money.payLeft _ _ _ q500 _ (HeckeWeil.Money.payLeaf 0 886200000 q5)
                                                        let q502 := HeckeWeil.Money.scale 17724000 q15
                                                        let q503 := HeckeWeil.Money.scale 886200000 q20
                                                        let q504 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q503
                                                        let q505 := HeckeWeil.Money.scale 6931 1 + q504
                                                        have q506 := HeckeWeil.Money.payRight _ _ _ q505 _ (HeckeWeil.Money.payRight _ _ _ q502 _ q501)
                                                        let q507 := HeckeWeil.Money.scale 8862 q271
                                                        let q508 := HeckeWeil.Money.scale 8862 q9
                                                        let q509 := q508 + HeckeWeil.Money.scale 8862 q12
                                                        let q510 := HeckeWeil.Money.scale 8862 q275
                                                        let q511 := HeckeWeil.Money.scale 8862 q33
                                                        let q512 := HeckeWeil.Money.scale 886200000 q37
                                                        let q513 := q510 + (q511 + q512)
                                                        let q514 := q507 + q509 + q513
                                                        let q515 := q49 + q500
                                                        let q516 := q502 + q515
                                                        let q517 := q505 + q516
                                                        let q518 := q502 + (HeckeWeil.Money.scale 886200000 q5 + q500)
                                                        have q519 := HeckeWeil.Money.payScale 8862000 100 (q517 + q514) (q505 + q518 + q514) q5 (HeckeWeil.Money.payLeft _ _ _ q514 _ q506)
                                                        have q520 := HeckeWeil.Money.payLeft _ _ _ q514 _ (@HeckeWeil.Money.payRight 8862000 q516 _ q505 q15 (@HeckeWeil.Money.payLeft 8862000 q502 _ q515 q15
                                                          (@HeckeWeil.Money.payLeaf 17724000 8862000 q15)))
                                                        have q522 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeaf 0 8862 q270)
                                                        have q523 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 26586000 q15) _ q522
                                                        have q524 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q505 _ q523)
                                                        let q525 := q49 + q335
                                                        have q526 := HeckeWeil.Money.payLeft _ _ _ q525 _ (HeckeWeil.Money.payLeaf 26586000 8862000 q15)
                                                        have q527 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payRight _ _ _ q505 _ q526)
                                                        let q528 := HeckeWeil.Money.scale 35448000 q15
                                                        let q529 := q528 + q525
                                                        have q530 := HeckeWeil.Money.payScale 8862 1000 (q505 + (HeckeWeil.Money.scale 26586000 q15 + q525) + q514) (q505 + q529 + q514) q15 q527
                                                        let q532 := q528 + q515
                                                        have q533 := HeckeWeil.Money.payRight 8862 q529 q532 q505 q270 (HeckeWeil.Money.payRight _ _ _ q528 _ q522)
                                                        have q534 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q514 _ q533)
                                                        let q535 := q505 + q532
                                                        have q536 := HeckeWeil.Money.payRight _ _ _ q535 _ (@HeckeWeil.Money.payLeft 8862 _ _ q513 q271 (@HeckeWeil.Money.payLeft 8862 q507 _ q509 q271
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q271)))
                                                        have q539 := HeckeWeil.Money.payLeft _ _ _ q515 _ (HeckeWeil.Money.payLeaf 17724000 17724000 q15)
                                                        let q540 := HeckeWeil.Money.scale 17724 q271
                                                        let q541 := q540 + q509 + q513
                                                        have q542 := HeckeWeil.Money.payLeft _ _ _ q541 _ (HeckeWeil.Money.payRight _ _ _ q505 _ q539)
                                                        have q543 := HeckeWeil.Money.payScale 8862 2000 (q517 + q541) (q535 + q541) q15 q542
                                                        have q544 := HeckeWeil.Money.payLeft _ _ _ q513 _ (@HeckeWeil.Money.payRight 8862 q509 _ q540 q9 (@HeckeWeil.Money.payLeft 8862 q508 _ _ q9 (@HeckeWeil.Money.payLeaf 8862 8862 q9)))
                                                        let q546 := HeckeWeil.Money.scale 17724 q9
                                                        have q547 := HeckeWeil.Money.payRight _ _ _ q546 _ (HeckeWeil.Money.payLeaf 0 8862 q12)
                                                        have q548 := HeckeWeil.Money.payLeft _ _ _ q513 _ (HeckeWeil.Money.payRight _ _ _ q540 _ q547)
                                                        have q549 := HeckeWeil.Money.payLeft _ _ _ q513 _ (@HeckeWeil.Money.payRight 8862 _ _ q540 q9 (@HeckeWeil.Money.payLeft 8862 q508 q546 q359 q9 (@HeckeWeil.Money.payLeaf 8862 8862 q9)))
                                                        have q550 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q517 _ q549)
                                                        have q552 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 886200000 q20)
                                                        have q553 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q552
                                                        let q554 := q508 + q359
                                                        let q555 := q540 + q554
                                                        have q556 := HeckeWeil.Money.payLeft _ _ _ (q555 + q513) _ (HeckeWeil.Money.payLeft _ _ _ q516 _ q553)
                                                        have q557 := HeckeWeil.Money.payRight _ _ _ q555 _ (@HeckeWeil.Money.payRight 886200000 _ _ q510 q37 (@HeckeWeil.Money.payRight 886200000 q512 _ q511 q37
                                                          (@HeckeWeil.Money.payLeaf 886200000 886200000 q37)))
                                                        let q558 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q516
                                                        let q561 := HeckeWeil.Money.scale 1772400000 q37
                                                        let q562 := q511 + q561
                                                        have q563 := HeckeWeil.Money.payLeft _ _ _ q562 _ (HeckeWeil.Money.payLeaf 0 8862 q275)
                                                        have q564 := HeckeWeil.Money.payRight _ _ _ q558 _ (HeckeWeil.Money.payRight _ _ _ q555 _ q563)
                                                        have q565 := HeckeWeil.Money.payLeaf 27724 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q566 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q565)
                                                        have q567 := HeckeWeil.Money.payLeft _ _ _ (q555 + (q393 + q562)) _ (HeckeWeil.Money.payLeft _ _ _ q516 _ q566)
                                                        have q568 := HeckeWeil.Money.payRight _ _ _ q555 _ (@HeckeWeil.Money.payRight 8862 q562 _ q393 q33 (@HeckeWeil.Money.payLeft 8862 q511 _ q561 q33
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q33)))
                                                        let q569 := HeckeWeil.Money.scale 36586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128
                                                        let q570 := HeckeWeil.Money.scale 6931 1 + q569 + q516
                                                        have q571 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q567 (HeckeWeil.Money.payRight _ _ _ q570 _ q568)
                                                        have q573 := HeckeWeil.Money.payLeft _ _ _ q569 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                                        let q574 := HeckeWeil.Money.scale 17724 q33
                                                        let q575 := q574 + q561
                                                        let q576 := q555 + (q393 + q575)
                                                        have q577 := HeckeWeil.Money.payLeft _ _ _ q576 _ (HeckeWeil.Money.payLeft _ _ _ q516 _ q573)
                                                        let q578 := HeckeWeil.Money.scale 0 1 + q569 + q516 + q576
                                                        have q579 := HeckeWeil.Money.payScale 1 6931 q578 (q570 + q576) 1 q577
                                                        have q580 := HeckeWeil.Money.payLeaf 36586 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q581 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q580)
                                                        have q582 := HeckeWeil.Money.payLeft _ _ _ q576 _ (HeckeWeil.Money.payLeft _ _ _ q516 _ q581)
                                                        let q583 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128)
                                                        let q584 := q583 + q516
                                                        have q585 := HeckeWeil.Money.payScale 1 10000 q578 (q584 + q576) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q582
                                                        have q586 := HeckeWeil.Money.payRight _ _ _ q555 _ (@HeckeWeil.Money.payRight 886200000 _ q575 q393 q37 (@HeckeWeil.Money.payRight 886200000 q512 q561 q574 q37
                                                          (@HeckeWeil.Money.payLeaf 886200000 886200000 q37)))
                                                        have q589 := HeckeWeil.Money.payLeft _ _ _ q554 _ (HeckeWeil.Money.payLeaf 8862 8862 q271)
                                                        let q590 := q574 + q512
                                                        have q591 := HeckeWeil.Money.payLeft _ _ _ (q393 + q590) _ q589
                                                        let q592 := q583 + q518
                                                        let q594 := q507 + q554
                                                        have q595 := HeckeWeil.Money.payLeft _ _ _ (q594 + (q510 + q590)) _ (@HeckeWeil.Money.payLeft 886200000 q583 _ q518 q20 (@HeckeWeil.Money.payRight 886200000 _ _ _ q20
                                                          (@HeckeWeil.Money.payRight 886200000 q128 q503 _ q20 (HeckeWeil.Money.payLeaf 0 886200000 q20))))
                                                        have q597 := HeckeWeil.Money.payRight _ _ _ q594 _ (@HeckeWeil.Money.payRight 8862 _ q590 q510 q33 (@HeckeWeil.Money.payLeft 8862 q511 q574 q512 q33
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q33)))
                                                        let q598 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q503) + q518
                                                        have q599 := HeckeWeil.Money.payLeaf 46586 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q600 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q599)
                                                        let q601 := q594 + q513
                                                        have q602 := HeckeWeil.Money.payLeft _ _ _ q601 _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q600)
                                                        let q603 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q503) + q518
                                                        have q604 := HeckeWeil.Money.payScale 8862 1 (q598 + q601) (q603 + q601) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q602
                                                        have q605 := HeckeWeil.Money.payRight _ _ _ q603 _ (@HeckeWeil.Money.payLeft 8862 q594 _ q513 q12 (@HeckeWeil.Money.payRight 8862 q554 q509 q507 q12
                                                          (@HeckeWeil.Money.payRight 8862 q359 _ q508 q12 (HeckeWeil.Money.payLeaf 0 8862 q12))))
                                                        have q607 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q608 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q503 _ q607)
                                                        have q609 := HeckeWeil.Money.payLeft _ _ _ q514 _ (HeckeWeil.Money.payLeft _ _ _ q518 _ q608)
                                                        have q610 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q504 + q518 + q514) (q603 + q514) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q609
                                                        have q616 := fun (q487 : q15 = q268) (q488 : q270 = HeckeWeil.Money.scale 1000 q15) (q489 : q271 = -q270) (q490 : q9 = q272) (q491 : q12 = q273) (q492 : q37 = q20) (q493 : q275 = q276)
                                                          (q494 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q495 : q37 ≤ q5) (q496 : q271 < q275) (q497 : 0 < q20)
                                                          (q498 : q33 < q277) => have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q520 (HeckeWeil.Money.flipEq _ _ q487) :); have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q524 q530
                                                          (HeckeWeil.Money.weakenEq _ _ q488) :); have q537 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q536 (@HeckeWeil.Money.flipEq q271 _ q489) :);
                                                          have q538 := (HeckeWeil.Money.stepLL _ _ _ q521 (HeckeWeil.Money.stepLL _ _ _ q531 q537) :); have q545 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q543
                                                          (HeckeWeil.Money.payRight _ _ _ q517 _ q544) (HeckeWeil.Money.flipEq _ _ q490) :); have q551 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q517 _ q548) q550
                                                          (HeckeWeil.Money.weakenEq _ _ q491) :); have q559 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q556 (HeckeWeil.Money.payRight _ _ _ q558 _ q557) (HeckeWeil.Money.flipEq _ _ q492) :);
                                                          have q560 := (HeckeWeil.Money.stepLL _ _ _ q545 (HeckeWeil.Money.stepLL _ _ _ q551 q559) :); have q572 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q564 q571
                                                          (HeckeWeil.Money.weakenEq _ _ q493) :); have q587 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q584 _ q586) (@HeckeWeil.Money.payLeft 886200000 q584 _ _ q5
                                                          (@HeckeWeil.Money.payRight 886200000 q516 q518 q583 q5 (HeckeWeil.Money.payRight _ _ _ q502 _ q501))) q495 :); have q588 := (HeckeWeil.Money.stepTL _ _ _
                                                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q579 q585 q494) q587 :); have q593 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q592 _ q591)
                                                          (@HeckeWeil.Money.payRight 8862 _ _ q592 q275 (@HeckeWeil.Money.payRight 8862 _ _ _ q275 (@HeckeWeil.Money.payLeft 8862 q393 q510 q590 q275
                                                          (HeckeWeil.Money.payLeaf 0 8862 q275)))) q496 :); have q596 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 886200000 _) q595 q497 :);
                                                          have q606 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q598 _ q597) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q604 q605) q498 :); have q615 := (fun
                                                          (q499 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q611 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q610 (@HeckeWeil.Money.payLeft 6931 _ _ q514 _
                                                          (@HeckeWeil.Money.payLeft 6931 _ q505 q518 _ (@HeckeWeil.Money.payLeft 6931 _ _ q504 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q499 :); have q612 := (HeckeWeil.Money.stepTT _ _ _
                                                          (HeckeWeil.Money.stepTT _ _ _ q593 q596) (HeckeWeil.Money.stepTT _ _ _ q606 q611) :); have q613 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q572 q588) q612 :);
                                                          have q614 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q538 q560) q613 :); (HeckeWeil.Money.crash _ q614 :) :); (HeckeWeil.Money.refuteLt _ _ q615 :)
                                                        have q617 := HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.DB.evenPos _ 100 q153)
                                                        have q618 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q269) q617
                                                        have q619 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 2000)
                                                        have q620 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                        have q621 := HeckeWeil.Money.NormLemma.tr _ _ _ q620 (HeckeWeil.Money.NormLemma.rpnat q4 99)
                                                        have q622 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q621
                                                        have q623 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q622 (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                        have q624 := HeckeWeil.Money.NormLemma.tr _ _ _ q623 (HeckeWeil.Money.NormLemma.rpnat q7 1999)
                                                        let q625 := Param.X p ^ 100
                                                        have q626 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q625 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2000) q624
                                                        have q627 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q626)
                                                        have q628 := HeckeWeil.Money.NormLemma.tr _ _ _ q627 (HeckeWeil.Money.NormLemma.ti1' q11)
                                                        have q629 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000)
                                                        have q630 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q625 (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000)
                                                          (@HeckeWeil.Money.NormLemma.tr _ _ q24 (@HeckeWeil.Money.NormLemma.co₂ _ q625 q7 _ _ q622 (@HeckeWeil.Money.NormLemma.qp_nat 2999)) (@HeckeWeil.Money.NormLemma.rpnat q7 2999))
                                                        have q631 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q630)
                                                        have q632 := HeckeWeil.Money.NormLemma.tr _ _ _ q631 (HeckeWeil.Money.NormLemma.ti1' q27)
                                                        have q633 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q629 q632)
                                                        have q634 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q619 q628) q633
                                                        have q635 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q634
                                                        have q636 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000)
                                                        have q637 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q625 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000)
                                                          (@HeckeWeil.Money.NormLemma.tr _ _ q269 (@HeckeWeil.Money.NormLemma.co₂ _ q625 q7 _ _ q622 (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat q7 999))
                                                        have q638 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q637)
                                                        have q639 := HeckeWeil.Money.NormLemma.tr _ _ _ q638 (HeckeWeil.Money.NormLemma.ti1' (q269⁻¹))
                                                        have q640 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q635 (HeckeWeil.Money.NormLemma.tr _ _ _ q636 q639)
                                                        have q642 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q269) (HeckeWeil.Money.DB.evenNN q7 500)
                                                        have q644 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                        have q647 := HeckeWeil.Money.payRight _ _ _ q29 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q142 _ q34 q31
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31))
                                                        have q648 := HeckeWeil.Money.payRight _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q246 _ q647)
                                                        have q653 := fun (q649 : 0 < q274) => have q652 := (fun (q650 : q32 ≤ 0) => have q651 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q32) q650 :);
                                                          (HeckeWeil.Money.absurdLe _ _ q651 q649 :) :); (HeckeWeil.Money.refuteLe _ _ q652 :)
                                                        let q657 := HeckeWeil.Money.scale 2 q11
                                                        let q659 := HeckeWeil.Money.scale 2 q30
                                                        let q660 := HeckeWeil.Money.scale 0 q32
                                                        have q661 := HeckeWeil.Money.payLeft _ _ _ (q659 + q660) _ (HeckeWeil.Money.payLeaf 2 2 q11)
                                                        have q662 := HeckeWeil.Money.payLeft _ _ _ q660 _ (HeckeWeil.Money.payLeaf 2 2 q30)
                                                        let q663 := HeckeWeil.Money.scale 4 q11
                                                        have q664 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q661 (HeckeWeil.Money.payRight _ _ _ q663 _ q662)
                                                        let q666 := HeckeWeil.Money.scale 4 q30
                                                        let q667 := q666 + q660
                                                        have q668 := HeckeWeil.Money.payScale 1 2 (q657 + q667) (q663 + q667) q11 (@HeckeWeil.Money.payLeft 2 q657 q663 _ q11 (HeckeWeil.Money.payLeaf 2 2 q11))
                                                        have q669 := HeckeWeil.Money.payRight _ _ _ q666 _ (HeckeWeil.Money.payLeaf 0 1 q32)
                                                        have q674 := fun (q655 : q32 = q32) (q656 : q657 ≤ q32) => have q665 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q657 q32
                                                          (@HeckeWeil.Money.payRight 2 _ _ q659 q32 (@HeckeWeil.Money.payLeaf 0 2 q32))) q664 (HeckeWeil.Money.weakenEq _ _ q655) :); have q670 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q668
                                                          (HeckeWeil.Money.payRight _ _ _ q657 _ q669) q656 :); have q673 := (fun (q658 : q659 < q32) => have q671 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q30
                                                          (@HeckeWeil.Money.payRight 2 _ _ q657 q30 (@HeckeWeil.Money.payLeft 2 q659 q666 _ q30 (HeckeWeil.Money.payLeaf 2 2 q30)))) (@HeckeWeil.Money.payRight 1 _ _ q657 q32
                                                          (@HeckeWeil.Money.payRight 1 _ _ q659 q32 (@HeckeWeil.Money.payLeaf 1 1 q32))) q658 :); have q672 := (HeckeWeil.Money.stepLT _ _ _ q665 (HeckeWeil.Money.stepLT _ _ _ q670 q671) :);
                                                          (HeckeWeil.Money.crash _ q672 :) :); (HeckeWeil.Money.refuteLt _ _ q673 :)
                                                        have q680 := fun (q675 : q277 ≤ q33) (q676 : 0 < q32) => have q679 := (fun (q677 : q32 < q657) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q32 q33
                                                          (HeckeWeil.Money.Bridge.right q32) _ q657 q277 (@HeckeWeil.Money.Bridge.dyadic _ q11 q12 (@HeckeWeil.Money.Bridge.right q11) 1) q676 q677) q675 :);
                                                          (HeckeWeil.Money.refuteLt _ _ q679 :)
                                                        have q684 := HeckeWeil.Money.payLeft _ _ _ q52 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q16 _ q468)
                                                        let q685 := q36 + q246
                                                        have q686 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payRight _ _ _ q260 _ q684)
                                                        have q687 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264 1179418683747972714364056389358508620906496
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q688 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q21 _ q687)
                                                        have q689 := HeckeWeil.Money.payLeft _ _ _ q685 _ (HeckeWeil.Money.payLeft _ _ _ q53 _ q688)
                                                        have q690 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q260 + q53 + q685) (q54 + q685) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q689
                                                        have q691 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ q159)
                                                        have q692 := HeckeWeil.Money.payRight _ _ _ q54 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q691)
                                                        have q706 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payLeaf 0 1772400000 q5)
                                                        let q707 := HeckeWeil.Money.scale 53172000 q15
                                                        let q708 := HeckeWeil.Money.scale 1772400000 q20
                                                        let q709 := HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q708
                                                        let q710 := HeckeWeil.Money.scale 6931 1 + q709
                                                        have q711 := HeckeWeil.Money.payRight _ _ _ q710 _ (HeckeWeil.Money.payRight _ _ _ q707 _ q706)
                                                        let q712 := HeckeWeil.Money.scale 17724 q25
                                                        let q713 := q712 + HeckeWeil.Money.scale 17724 q28
                                                        let q714 := HeckeWeil.Money.scale 17724 q12 + q713
                                                        let q715 := HeckeWeil.Money.scale 17724 q31
                                                        let q716 := q715 + q575
                                                        let q717 := q714 + q716
                                                        let q718 := q49 + q546
                                                        let q719 := q707 + q718
                                                        let q720 := q710 + q719
                                                        let q721 := q707 + (HeckeWeil.Money.scale 1772400000 q5 + q546)
                                                        have q722 := HeckeWeil.Money.payScale 17724000 100 (q720 + q717) (q710 + q721 + q717) q5 (HeckeWeil.Money.payLeft _ _ _ q717 _ q711)
                                                        have q723 := HeckeWeil.Money.payLeft _ _ _ q717 _ (@HeckeWeil.Money.payRight 17724000 q719 _ q710 q15 (@HeckeWeil.Money.payLeft 17724000 q707 _ q718 q15
                                                          (@HeckeWeil.Money.payLeaf 53172000 17724000 q15)))
                                                        have q725 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeaf 0 17724 q9)
                                                        have q726 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70896000 q15) _ q725
                                                        have q727 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payRight _ _ _ q710 _ q726)
                                                        let q728 := q49 + q66
                                                        have q729 := HeckeWeil.Money.payLeft _ _ _ q728 _ (HeckeWeil.Money.payLeaf 70896000 35448000 q15)
                                                        have q730 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payRight _ _ _ q710 _ q729)
                                                        let q731 := HeckeWeil.Money.scale 106344000 q15
                                                        let q732 := q731 + q728
                                                        have q733 := HeckeWeil.Money.payScale 17724 2000 (q710 + (HeckeWeil.Money.scale 70896000 q15 + q728) + q717) (q710 + q732 + q717) q15 q730
                                                        let q735 := q731 + q718
                                                        have q736 := HeckeWeil.Money.payRight 17724 q732 q735 q710 q9 (HeckeWeil.Money.payRight _ _ _ q731 _ q725)
                                                        have q737 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q717 _ q736)
                                                        let q738 := q710 + q735
                                                        have q739 := HeckeWeil.Money.payRight _ _ _ q738 _ (@HeckeWeil.Money.payLeft 17724 q714 _ q716 q12 (@HeckeWeil.Money.payLeft 17724 _ _ q713 q12
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q12)))
                                                        have q742 := HeckeWeil.Money.payLeft _ _ _ q718 _ (HeckeWeil.Money.payLeaf 53172000 53172000 q15)
                                                        let q743 := HeckeWeil.Money.scale 35448 q12
                                                        let q744 := q743 + q713
                                                        let q745 := q744 + q716
                                                        have q746 := HeckeWeil.Money.payLeft _ _ _ q745 _ (HeckeWeil.Money.payRight _ _ _ q710 _ q742)
                                                        have q747 := HeckeWeil.Money.payScale 17724 3000 (q720 + q745) (q738 + q745) q15 q746
                                                        have q748 := HeckeWeil.Money.payLeft _ _ _ q716 _ (@HeckeWeil.Money.payRight 17724 q713 _ q743 q25 (@HeckeWeil.Money.payLeft 17724 q712 _ _ q25
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q25)))
                                                        have q750 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q25) _ (HeckeWeil.Money.payLeaf 0 17724 q28)
                                                        have q751 := HeckeWeil.Money.payLeft _ _ _ q716 _ (HeckeWeil.Money.payRight _ _ _ q743 _ q750)
                                                        have q752 := HeckeWeil.Money.payLeft _ _ _ q716 _ (@HeckeWeil.Money.payRight 17724 _ _ q743 q25 (@HeckeWeil.Money.payLeft 17724 q712 _ q94 q25
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q25)))
                                                        have q753 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q720 _ q752)
                                                        have q755 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1772400000 q20)
                                                        have q756 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q755
                                                        let q757 := q743 + (q712 + q94)
                                                        have q758 := HeckeWeil.Money.payLeft _ _ _ (q757 + q716) _ (HeckeWeil.Money.payLeft _ _ _ q719 _ q756)
                                                        have q759 := HeckeWeil.Money.payRight _ _ _ q715 _ (@HeckeWeil.Money.payRight 1772400000 q561 _ q574 q37 (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q37))
                                                        let q760 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128) + q719
                                                        have q761 := HeckeWeil.Money.payRight _ _ _ q760 _ (HeckeWeil.Money.payRight _ _ _ q757 _ q759)
                                                        let q764 := q574 + HeckeWeil.Money.scale 3544800000 q37
                                                        have q765 := HeckeWeil.Money.payLeft _ _ _ q764 _ (HeckeWeil.Money.payLeaf 0 17724 q31)
                                                        have q766 := HeckeWeil.Money.payRight _ _ _ q760 _ (HeckeWeil.Money.payRight _ _ _ q757 _ q765)
                                                        have q767 := HeckeWeil.Money.payLeaf 45448 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q768 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q767)
                                                        let q769 := q142 + q764
                                                        have q770 := HeckeWeil.Money.payLeft _ _ _ (q757 + q769) _ (HeckeWeil.Money.payLeft _ _ _ q719 _ q768)
                                                        have q771 := HeckeWeil.Money.payLeft _ _ _ q769 _ (@HeckeWeil.Money.payRight 17724 _ q713 q743 q28 (@HeckeWeil.Money.payRight 17724 q94 _ q712 q28
                                                          (HeckeWeil.Money.payLeaf 0 17724 q28)))
                                                        let q772 := HeckeWeil.Money.scale 63172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128
                                                        let q773 := HeckeWeil.Money.scale 6931 1 + q772 + q719
                                                        have q774 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q770 (HeckeWeil.Money.payRight _ _ _ q773 _ q771)
                                                        let q776 := q744 + q769
                                                        let q777 := HeckeWeil.Money.scale 0 1 + q772 + q719 + q776
                                                        have q778 := HeckeWeil.Money.payScale 1 6931 q777 (q773 + q776) 1 (@HeckeWeil.Money.payLeft 6931 _ q773 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q719 _
                                                          (@HeckeWeil.Money.payLeft 6931 _ _ q772 _ (HeckeWeil.Money.payLeaf 0 6931 1))))
                                                        have q779 := HeckeWeil.Money.payLeaf 63172 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q780 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q128 _ q779)
                                                        have q781 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q719 _ q780)
                                                        let q782 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 73172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q128)
                                                        let q783 := q782 + q719
                                                        have q784 := HeckeWeil.Money.payScale 1 10000 q777 (q783 + q776) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q781
                                                        have q785 := HeckeWeil.Money.payRight _ _ _ q142 _ (@HeckeWeil.Money.payRight 1772400000 q561 _ q574 q37 (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q37))
                                                        have q786 := HeckeWeil.Money.payRight _ _ _ q783 _ (HeckeWeil.Money.payRight _ _ _ q744 _ q785)
                                                        let q789 := q142 + q575
                                                        let q790 := q744 + q789
                                                        have q791 := HeckeWeil.Money.payLeft _ _ _ q790 _ (@HeckeWeil.Money.payLeft 1772400000 q782 _ q721 q20 (@HeckeWeil.Money.payRight 1772400000 _ _ _ q20
                                                          (@HeckeWeil.Money.payRight 1772400000 q128 q708 _ q20 (HeckeWeil.Money.payLeaf 0 1772400000 q20))))
                                                        have q793 := HeckeWeil.Money.payLeaf 55448 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q708 _ q793)
                                                        let q795 := q714 + q789
                                                        have q796 := HeckeWeil.Money.payLeft _ _ _ q795 _ (HeckeWeil.Money.payLeft _ _ _ q721 _ q794)
                                                        let q797 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q708) + q721
                                                        let q798 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 73172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q708) + q721
                                                        have q799 := HeckeWeil.Money.payScale 17724 1 (q797 + q795) (q798 + q795) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q796
                                                        have q800 := HeckeWeil.Money.payLeft _ _ _ q789 _ (@HeckeWeil.Money.payLeft 17724 _ q743 q713 q12 (@HeckeWeil.Money.payLeaf 17724 17724 q12))
                                                        have q801 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q799 (HeckeWeil.Money.payRight _ _ _ q798 _ q800)
                                                        have q802 := HeckeWeil.Money.payRight _ _ _ q714 _ (@HeckeWeil.Money.payRight 17724 q575 _ q142 q33 (@HeckeWeil.Money.payLeft 17724 q574 _ q561 q33
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q33)))
                                                        have q804 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payLeaf 0 17724 q31)
                                                        have q805 := HeckeWeil.Money.payRight _ _ _ q798 _ (HeckeWeil.Money.payRight _ _ _ q714 _ q804)
                                                        have q807 := HeckeWeil.Money.payLeaf 45448 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q808 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q708 _ q807)
                                                        have q809 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payLeft _ _ _ q721 _ q808)
                                                        have q810 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q709 + q721 + q717) (q798 + q717) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q809
                                                        have q816 := fun (q693 : q15 = q268) (q694 : q9 = q272) (q695 : q12 = q273) (q696 : q25 = HeckeWeil.Money.scale 3000 q15) (q697 : q28 = -q25) (q698 : q37 = q20) (q699 : q31 = Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0) + q28) (q700 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q701 : q37 ≤ q5)
                                                          (q702 : 0 < q20) (q703 : q277 ≤ q33) (q704 : q33 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31) =>
                                                          have q724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q722 q723 (HeckeWeil.Money.flipEq _ _ q693) :); have q734 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q727 q733
                                                          (HeckeWeil.Money.weakenEq _ _ q694) :); have q740 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q737 q739 (HeckeWeil.Money.flipEq _ _ q695) :);
                                                          have q741 := (HeckeWeil.Money.stepLL _ _ _ q724 (HeckeWeil.Money.stepLL _ _ _ q734 q740) :); have q749 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q747
                                                          (HeckeWeil.Money.payRight _ _ _ q720 _ q748) (HeckeWeil.Money.flipEq _ _ q696) :); have q754 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q720 _ q751) q753
                                                          (@HeckeWeil.Money.weakenEq q28 _ q697) :); have q762 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q758 q761 (HeckeWeil.Money.flipEq _ _ q698) :);
                                                          have q763 := (HeckeWeil.Money.stepLL _ _ _ q749 (HeckeWeil.Money.stepLL _ _ _ q754 q762) :); have q775 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q766 q774
                                                          (@HeckeWeil.Money.weakenEq q31 _ q699) :); have q787 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q786 (@HeckeWeil.Money.payLeft 1772400000 q783 _ _ q5
                                                          (@HeckeWeil.Money.payRight 1772400000 q719 q721 q782 q5 (HeckeWeil.Money.payRight _ _ _ q707 _ q706))) q701 :); have q788 := (HeckeWeil.Money.stepTL _ _ _
                                                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q778 q784 q700) q787 :); have q792 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1772400000 _) q791 q702 :);
                                                          have q803 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q801 (HeckeWeil.Money.payRight _ _ _ q797 _ q802) q703 :); have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (HeckeWeil.Money.payRight _ _ _ q797 _ q802) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q799 q805) q704 :); have q815 := (fun (q705 : HeckeWeil.Money.scale 4 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q811 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q810 (@HeckeWeil.Money.payLeft 6931 _ _ q717 _
                                                          (@HeckeWeil.Money.payLeft 6931 _ q710 q721 _ (@HeckeWeil.Money.payLeft 6931 _ _ q709 _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q705 :); have q812 := (HeckeWeil.Money.stepTT _ _ _
                                                          (HeckeWeil.Money.stepTL _ _ _ q792 q803) (HeckeWeil.Money.stepLT _ _ _ q806 q811) :); have q813 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q775 q788) q812 :);
                                                          have q814 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q741 q763) q813 :); (HeckeWeil.Money.crash _ q814 :) :); (HeckeWeil.Money.refuteLt _ _ q815 :)
                                                        have q823 := fun (q1 : ¬q3 ≤ 1 / Param.P p ^ 1000) => have q641 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q640 q1) :);
                                                          have q643 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q642 q641) :); have q645 := (HeckeWeil.Money.protectCut _ q486 (HeckeWeil.Money.protectCut _ q616)
                                                          (@HeckeWeil.Money.Bridge.tangent _ q20 q40 (@HeckeWeil.Money.Bridge.right q20) 128 (HeckeWeil.Money.DB.mulPP _ _ q182 q190)) q191 (HeckeWeil.Money.DB.mulPP _ _ q182 q190)
                                                          (HeckeWeil.Money.DB.logPosLt _ _ q618 q641) q643 q222 (HeckeWeil.Money.DB.rpLog _ _ _ q130 q131) (@HeckeWeil.Money.DB.logPosLe _ q19
                                                          (@Real.exp_pos _) q189) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q644 (Real.log_inv q8) (HeckeWeil.Money.DB.powLog q7 2000)
                                                          (Real.log_inv q269) (HeckeWeil.Money.DB.powLog q7 1000) (HeckeWeil.Money.DB.powLog q4 100) HeckeWeil.Money.DB.onePos :); have q646 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q265
                                                          (HeckeWeil.Money.payRight _ _ _ q259 _ q266) q645 :); have q654 := (HeckeWeil.Money.protectCut _ q653 (HeckeWeil.Money.stepLT _ _ _ q642 q641) :);
                                                          have q681 := (HeckeWeil.Money.protectCut _ q674 (HeckeWeil.Money.NormLemma.rr q32) (HeckeWeil.Money.protectCut _ q680 q645 q654) :); have q682 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                          (HeckeWeil.Money.Bridge.right q32) _ q659 _ (@HeckeWeil.Money.Bridge.dyadic _ q30 q31 (@HeckeWeil.Money.Bridge.right q30) 1) q654 q681 :);
                                                          have q683 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q259 _ q266) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q262 q648) q682 :);
                                                          have q817 := (HeckeWeil.Money.protectCut _ q816 (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog q7 2000) (Real.log_inv q8) (HeckeWeil.Money.DB.powLog q7 3000)
                                                          (Real.log_inv q24) (HeckeWeil.Money.DB.rpLog _ _ _ q130 q131) (HeckeWeil.Money.DB.mulLogP _ _ q156) HeckeWeil.Money.LogConst.lower q222
                                                          (HeckeWeil.Money.DB.mulPP _ _ q182 q190) q645 q682 :); have q818 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q478 2) HeckeWeil.Money.DB.onePos q817 :); have q819 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q686
                                                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ q690 q692) q818 :); have q820 := (HeckeWeil.Money.stepLL _ _ _ q646 (HeckeWeil.Money.stepLL _ _ _ q683 q819) :);
                                                          have q821 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q231 q254) q820 :); have q822 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q89 q135)
                                                          (HeckeWeil.Money.stepTT _ _ _ q225 q821) :); (HeckeWeil.Money.crash _ q822 :)
                                                        exact Classical.byContradiction q823)
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end Stars
end OAI.NumberTheory.ShaFiniteness.Edge

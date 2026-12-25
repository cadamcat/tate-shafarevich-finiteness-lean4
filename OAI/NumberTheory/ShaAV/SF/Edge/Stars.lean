-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Edge.Stars

/- Modified from ShaFiniteness.Edge.Stars; see also credits in ShaFiniteness. -/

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
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

/-- Price a ray family, picking a cellwise endpoint according to each codeword. -/
def starV (T : TensorModel s) (code : V → ι → Γ) (x : V → Option Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

/-- Single-register input to thermal packing; rays are already normalized.
`none` means the root. -/
structure StarsV (T : TensorModel s) (p : Param) (Γ ι : Type) where
  code : V → ι → Γ
  x : V → Option Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (starV T code x none) (starV T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

namespace StarsV
variable (D : StarsV T p Γ ι)

abbrev ray := starV T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, starV, T.law.trace, D.center]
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
  rw [ray, starV, ← T.law.act]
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

lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by (set_option backward.isDefEq.respectTransparency false in
                                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q3 := 2 * (1 / Param.P p ^ 2000 + 2 * δ p)
                                                        let q4 : ℝ := Nat.cast p.t
                                                        let q5 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q4
                                                        let q6 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q5
                                                        let q7 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6
                                                        let q8 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7
                                                        let q9 : ℝ := Nat.cast (Param.r p)
                                                        let q10 := q9 ^ 100
                                                        let q11 := Real.log q10
                                                        let q12 := HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q11
                                                        let q13 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q12
                                                        let q14 := Real.log q9
                                                        have q15 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q14
                                                        let q16 := q10 ^ 2000
                                                        let q17 := Real.log q16
                                                        let q18 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17
                                                        let q19 := q16⁻¹
                                                        let q20 := Real.log q19
                                                        let q21 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20
                                                        let q22 := q18 + q21
                                                        have q23 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payLeft _ _ _ q22 _ q15)
                                                        let q24 := q10 ^ 3000
                                                        let q25 := Real.log q24
                                                        let q26 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                                        let q27 := q24⁻¹
                                                        let q28 := Real.log q27
                                                        let q29 := q26 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
                                                        let q30 := HeckeWeil.Money.NormLemma.qp 1 0 * q27
                                                        let q31 := Real.log q30
                                                        let q32 := q19 + q30
                                                        let q33 := Real.log q32
                                                        let q34 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q33
                                                        let q35 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31 + q34
                                                        let q36 := q29 + q35
                                                        let q37 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q4)
                                                        let q38 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37
                                                        let q39 := q38 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q40 := Real.log q5
                                                        let q41 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q40
                                                        let q42 := Real.log q4
                                                        let q43 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q42
                                                        let q44 := q43 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                        let q45 := q41 + q44
                                                        let q46 := q39 + q45
                                                        let q47 := q36 + q46
                                                        have q48 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q23)
                                                        let q49 := HeckeWeil.Money.scale 0 q14
                                                        let q50 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q14
                                                        let q51 := q50 + q22
                                                        let q52 := q13 + q51
                                                        let q53 := q8 + q52
                                                        have q54 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 100
                                                          (q8 + (q13 + (q49 + q22)) + q47) (q53 + q47) q14 q48
                                                        have q55 := HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q11
                                                        have q56 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q55
                                                        have q57 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeft _ _ _ (q49 + q22) _ q56)
                                                        have q58 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q9 100)
                                                        have q59 := HeckeWeil.Money.payLe _ _ _ _ _ _ q54 (HeckeWeil.Money.payLeft _ _ _ q47 _ q57) q58
                                                        let q60 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040000 q11
                                                        have q61 := HeckeWeil.Money.payRight _ _ _ q60 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q22 q49 q17
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q18 q21 q17
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17)))
                                                        have q62 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q61)
                                                        let q63 := HeckeWeil.Money.scale 0 q17
                                                        let q64 := q49 + (q63 + q21)
                                                        have q65 := HeckeWeil.Money.payLeaf 34028236692093846346337460743176821145599999999999999999999999999999999999999999999999999999999999696753965894736478899979084841105440678871040000 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q11
                                                        have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q65
                                                        have q67 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q66)
                                                        let q68 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 51042355038140769519506191114765231718399999999999999999999999999999999999999999999999999999999999545130948842104718349968627261658161018306560000 q11
                                                        have q69 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 2000
                                                          (q8 + (q60 + q64) + q47) (q8 + (q68 + q64) + q47) q11 (HeckeWeil.Money.payLeft _ _ _ q47 _ q67)
                                                        have q70 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q10 2000)
                                                        have q71 := HeckeWeil.Money.stepLL _ _ _ q59 (HeckeWeil.Money.payLe _ _ _ _ _ _ q62 q69 q70)
                                                        have q72 := HeckeWeil.Money.payRight _ _ _ q68 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q22 q49 q17
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q63 q18 q21 q17
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q17)))
                                                        have q73 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q72)
                                                        have q74 := HeckeWeil.Money.payRight _ _ _ q68 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q22 _ q49 q20
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21 _ q18 q20
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20)))
                                                        have q75 := HeckeWeil.Money.payLeft _ _ _ q47 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q74)
                                                        have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q73) q75 (@HeckeWeil.Money.flipEq q20 _ (@Real.log_inv q16))
                                                        let q77 := q18 + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q20
                                                        let q78 := q49 + q77
                                                        have q79 := HeckeWeil.Money.payLeaf 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280000 q11
                                                        have q80 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q79
                                                        have q81 := HeckeWeil.Money.payRight _ _ _ q8 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q80)
                                                        let q82 := q13 + q78
                                                        let q83 := q8 + q82
                                                        have q84 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 3000
                                                          (q83 + q47) (q8 + (q68 + q78) + q47) q11 (HeckeWeil.Money.payLeft _ _ _ q47 _ q81)
                                                        have q85 := HeckeWeil.Money.payLeft _ _ _ q46 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29 _ q35 q25
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q26 _ _ q25
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25)))
                                                        have q86 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q10 3000)
                                                        have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ q84 (HeckeWeil.Money.payRight _ _ _ q83 _ q85) q86
                                                        have q88 := HeckeWeil.Money.stepLL _ _ _ q71 (HeckeWeil.Money.stepLL _ _ _ q76 q87)
                                                        have q89 := HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q28
                                                        have q90 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q25) _ q89
                                                        have q91 := HeckeWeil.Money.payLeft _ _ _ q46 _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q90)
                                                        have q92 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
                                                        let q93 := HeckeWeil.Money.scale 0 q28
                                                        have q94 := HeckeWeil.Money.payLeft _ _ _ q35 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q92)
                                                        have q95 := HeckeWeil.Money.payRight _ _ _ q83 _ (HeckeWeil.Money.payLeft _ _ _ q46 _ q94)
                                                        have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q83 _ q91) (HeckeWeil.Money.payNeg _ _ _ _ q95) (@HeckeWeil.Money.weakenEq q28 _ (@Real.log_inv q24))
                                                        have q97 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
                                                        have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q97
                                                        have q99 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q98)
                                                        let q100 := q26 + q93
                                                        let q101 := q100 + q35
                                                        let q102 := q101 + q46
                                                        let q103 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7
                                                        let q104 := q103 + q82
                                                        let q105 := q104 + q102
                                                        have q106 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q105
                                                          (q83 + q102) 1 (HeckeWeil.Money.payLeft _ _ _ q102 _ q99)
                                                        have q107 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                        have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q107
                                                        have q109 := HeckeWeil.Money.payLeft _ _ _ q82 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q108)
                                                        have q110 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q105
                                                          (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q7 + q82 + q102)
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q102 _ q109)
                                                        have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ q106 q110 (@HeckeWeil.Money.flipEq _ _
                                                          (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
                                                        have q112 := HeckeWeil.Money.payRight _ _ _ q39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q44 _ q41 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q43 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        have q113 := HeckeWeil.Money.payRight _ _ _ q104 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q112)
                                                        have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q109) q113 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
                                                        have q115 := HeckeWeil.Money.payRight _ _ _ q103 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q13 _ q78 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q12 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        let q116 := q41 + (q43 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                        let q117 := q39 + q116
                                                        let q118 := q101 + q117
                                                        have q119 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q118 _ q115)
                                                          (HeckeWeil.Money.flipEq _ _ Real.log_one)
                                                        let q120 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q12
                                                        let q121 := q120 + q78
                                                        have q122 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q5
                                                        have q123 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q122
                                                        have q124 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q123
                                                        have q125 := HeckeWeil.Money.payLeft _ _ _ q118 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q124)
                                                        have q126 := HeckeWeil.Money.payRight _ _ _ q101 _
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q39 _ q116 q37
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q38 _ _ q37
                                                          (@HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37)))
                                                        let q127 := HeckeWeil.Money.scale 0 q5
                                                        let q128 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q121
                                                        have q129 := HeckeWeil.Money.NormLemma.ticomm q4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q130 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                        have q131 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q129 q130)
                                                        have q132 := HeckeWeil.Money.payLe _ _ _ _ _ _ q125 (HeckeWeil.Money.payRight _ _ _ q128 _ q126) q131
                                                        have q133 := HeckeWeil.Money.stepLL _ _ _ q114 (HeckeWeil.Money.stepLL _ _ _ q119 q132)
                                                        have q134 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q96 q111) q133
                                                        let q135 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000000 q37
                                                        let q136 := q135 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q137 := q136 + q116
                                                        have q138 := HeckeWeil.Money.payLeft _ _ _ q137 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q35 q100 q31
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q34 q31
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31)))
                                                        have q139 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999925039197390986465883653207728855780698357760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q140 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q139)
                                                        let q141 := HeckeWeil.Money.scale 0 q31
                                                        let q142 := q141 + q34
                                                        have q143 := HeckeWeil.Money.payLeft _ _ _ (q100 + q142 + q137) _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q140)
                                                        let q144 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999849227688864670585608647978939132140868075520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q121
                                                        have q145 := HeckeWeil.Money.payRight _ _ _ q144 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q137 q28
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q100 q29 q142 q28
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q93 _ q26 q28 q89)))
                                                        have q146 := HeckeWeil.Money.DB.rpPos _ q4 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                                        have q147 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q4)
                                                        have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q147
                                                        have q149 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q148
                                                        have q150 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) q149
                                                        have q151 := HeckeWeil.Money.Translate.yes _ _ q150 (Param.r_eq p)
                                                        have q152 := HeckeWeil.Money.stepTL _ _ _ q146 (HeckeWeil.Money.flipEq _ _ q151)
                                                        have q153 := HeckeWeil.Money.DB.evenPos _ 3000 (HeckeWeil.Money.DB.evenPos _ 100 q152)
                                                        have q154 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q24) q153
                                                        have q155 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q27) q154
                                                        have q156 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q155)
                                                        have q157 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q128 _ q138) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q143 q145) q156
                                                        let q158 := q29 + q142
                                                        have q159 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        have q160 := HeckeWeil.Money.payLeft _ _ _ (q41 + (HeckeWeil.Money.scale 0 q42 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _
                                                          (HeckeWeil.Money.payRight _ _ _ q135 _ q159)
                                                        have q161 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q160)
                                                        have q162 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q42
                                                        have q163 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q162
                                                        have q164 := HeckeWeil.Money.payRight _ _ _ q136 _ (HeckeWeil.Money.payRight _ _ _ q41 _ q163)
                                                        have q165 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q164)
                                                        let q166 := q135 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        have q167 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q40
                                                        have q168 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q42 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q167
                                                        have q169 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q166 _ q168)
                                                        have q178 := fun (q170 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q171 : HeckeWeil.Money.scale 10000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q173 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _
                                                          (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _ (@HeckeWeil.Money.payRight 69320000 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q170 :); have q174 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
                                                          (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _
                                                          (@HeckeWeil.Money.payLeaf 0 48045692 _))) q171 :); have q177 := (fun (q172 : Real.log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q175 := (HeckeWeil.Money.stepLT _ _ _
                                                          (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 138630000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q172) q174 :);
                                                          (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q173 q175) :) :); (HeckeWeil.Money.refuteLe _ _ q177 :)
                                                        have q179 := HeckeWeil.Money.protectCut _ q178 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
                                                        have q180 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                                        have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                                          (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                                          (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                                        have q182 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q181
                                                        have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ q182 (@HeckeWeil.Money.NormLemma.ti1' _)
                                                        have q184 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q183
                                                        have q185 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q184) (HeckeWeil.Money.NormLemma.rr q4)
                                                        have q186 := HeckeWeil.Money.Translate.yes _ _ q185 (Param.t_big p)
                                                        have q187 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q186
                                                        have q188 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q179 q187)
                                                        have q189 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q161 q165) (HeckeWeil.Money.payRight _ _ _ q144 _ q169) (HeckeWeil.Money.flipEq _ _ q188)
                                                        have q190 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q191 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q190)
                                                        let q192 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q40
                                                        let q193 := q192 + (HeckeWeil.Money.scale 0 q42 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
                                                        let q194 := q158 + (q166 + q193)
                                                        have q195 := HeckeWeil.Money.payLeft _ _ _ q194 _ (HeckeWeil.Money.payLeft _ _ _ q121 _ q191)
                                                        let q196 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                                        let q197 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q196 + q121 + q194
                                                        have q198 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q197
                                                          (q144 + q194) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q195
                                                        have q199 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
                                                        have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q199
                                                        have q201 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payLeft _ _ _ q196 _ q200)
                                                        let q202 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q196
                                                        let q203 := q202 + q121
                                                        have q204 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q197
                                                          (q203 + q194) 1 (HeckeWeil.Money.payLeft _ _ _ q194 _ q201)
                                                        have q205 := HeckeWeil.Money.payLt _ _ _ _ _ _ q198 q204 HeckeWeil.Money.LogConst.upper
                                                        have q206 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
                                                        have q207 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q42) _ q206
                                                        have q208 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q192 _ q207)
                                                        have q209 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q208)
                                                        have q210 := HeckeWeil.Money.payRight _ _ _ q158 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q166 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q44 q192 q42 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q43 _ q42 q162)))
                                                        have q211 := HeckeWeil.Money.payLe _ _ _ _ _ _ q209 (HeckeWeil.Money.payRight _ _ _ q203 _ q210) (@HeckeWeil.Money.DB.logPosLe _ q4 (@Real.exp_pos _) q186)
                                                        have q212 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q37
                                                        have q213 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q212
                                                        let q214 := q192 + q44
                                                        have q215 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payLeft _ _ _ q214 _ q213)
                                                        let q216 := q38 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q217 := q158 + (q216 + q214)
                                                        have q218 := HeckeWeil.Money.payLeft _ _ _ q217 _
                                                          (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q121 _ q202 q14
                                                          (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q78 _ q120 q14
                                                          (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000000 q49 q50 q77 q14 q15)))
                                                        have q219 := HeckeWeil.Money.DB.logPosLe _ _ q146 (HeckeWeil.Money.flipEq _ _ q151)
                                                        have q220 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q215) q218 q219
                                                        have q221 := HeckeWeil.Money.stepTL _ _ _ q205 (HeckeWeil.Money.stepLL _ _ _ q211 q220)
                                                        have q222 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q157 q189) q221
                                                        let q223 := q120 + (q50 + q77)
                                                        have q224 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q5
                                                        have q225 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q224
                                                        have q226 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q225
                                                        have q227 := HeckeWeil.Money.payLeft _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q226)
                                                        have q228 := HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 _) q227
                                                          (HeckeWeil.Money.DB.mulPP _ _ q179 q187)
                                                        let q229 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 q5
                                                        let q230 := HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q229
                                                        let q231 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q230 + q223
                                                        have q232 := HeckeWeil.Money.payRight _ _ _ q231 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q158 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q214 q216 q40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q41 q192 q44 q40 q167)))
                                                        have q233 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
                                                        have q234 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q233
                                                        have q235 := HeckeWeil.Money.payLeft _ _ _ q223 _ (HeckeWeil.Money.payLeft _ _ _ q230 _ q234)
                                                        have q236 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 (HeckeWeil.Money.payLeft _ _ _ q217 _ q235)
                                                        have q237 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 75482795759870253719299608918944551738015744
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q238 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q237)
                                                        have q239 := HeckeWeil.Money.payLeft _ _ _ q217 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q238)
                                                        let q240 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q229) + q223 + q217
                                                        have q241 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q240
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q230 + q223 + q217) (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) q239
                                                        have q242 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q236 (HeckeWeil.Money.payNeg _ _ _ _ q241)
                                                        let q243 := q216 + q45
                                                        let q244 := q158 + q243
                                                        let q245 := q40 + 1 + -HeckeWeil.Money.scale 128 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q246 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q231 + q244) q240 q245 q242
                                                        have q247 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971775998267 1733 q5
                                                        have q248 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q247
                                                        have q249 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q248
                                                        have q250 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeft _ _ _ q223 _ q249)
                                                        have q251 := HeckeWeil.Money.payLe _ _ _ _ _ _ q246 q250 (@HeckeWeil.Money.Bridge.tangent _ q5 q40 (@HeckeWeil.Money.Bridge.right q5) 128 (HeckeWeil.Money.DB.mulPP _ _ q179 q187))
                                                        let q252 := q120 + q51
                                                        have q253 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q254 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q253)
                                                        have q255 := HeckeWeil.Money.payLeft _ _ _ q244 _ (HeckeWeil.Money.payLeft _ _ _ q252 _ q254)
                                                        let q256 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6) + q252
                                                        let q257 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q6)
                                                        let q258 := q257 + q252
                                                        have q259 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1
                                                          (q256 + q244) (q258 + q244) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q255
                                                        have q260 := HeckeWeil.Money.payRight _ _ _ q50 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21 _ q18 q20
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q20))
                                                        have q261 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q120 _ q260)
                                                        have q262 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q259 (HeckeWeil.Money.payLeft _ _ _ q244 _ q261)
                                                        have q263 := HeckeWeil.Money.payLeft _ _ _ q243 _
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q142 _ q29 q33
                                                          (@HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q34 _ q141 q33
                                                          (@HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q33)))
                                                        let q265 := HeckeWeil.Money.scale 100 q14
                                                        let q266 := q10 ^ 1000
                                                        let q267 := Real.log q266
                                                        let q268 := Real.log q266⁻¹
                                                        let q269 := HeckeWeil.Money.scale 2000 q11
                                                        let q270 := -q17
                                                        let q271 := HeckeWeil.Money.NormLemma.qp 1 0 * q32
                                                        let q272 := Real.log q271
                                                        let q273 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) + q33
                                                        let q274 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q20
                                                        let q295 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q5
                                                        let q296 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q295
                                                        let q297 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q296
                                                        let q298 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q11
                                                        let q299 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q298
                                                        have q300 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q14
                                                        let q301 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q267
                                                        let q302 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q268
                                                        let q303 := q301 + q302
                                                        have q304 := HeckeWeil.Money.payRight _ _ _ q299 _ (HeckeWeil.Money.payLeft _ _ _ q303 _ q300)
                                                        let q305 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17
                                                        let q306 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q272
                                                        let q307 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33
                                                        let q308 := q306 + q307
                                                        let q309 := q305 + HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q20 + q308
                                                        let q310 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q37
                                                        let q311 := q310 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q312 := q311 + q45
                                                        let q313 := q309 + q312
                                                        have q314 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q304)
                                                        let q315 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q14 + q303
                                                        let q316 := q299 + q315
                                                        let q317 := q297 + q316
                                                        have q318 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 100
                                                          (q297 + (q299 + (q49 + q303)) + q313) (q317 + q313) q14 q314
                                                        have q319 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q11
                                                        have q320 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q319
                                                        have q321 := HeckeWeil.Money.payLeft _ _ _ (q49 + q303) _ q320
                                                        have q322 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q321)
                                                        let q324 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 q11
                                                        have q325 := HeckeWeil.Money.payRight _ _ _ q324 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q303 q49 q267
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q301 q302 q267
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q267)))
                                                        have q326 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q325)
                                                        let q327 := HeckeWeil.Money.scale 0 q267
                                                        let q328 := q49 + (q327 + q302)
                                                        have q329 := HeckeWeil.Money.payLeaf 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999886282737210526179587492156815414540254576640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880000 q11
                                                        have q330 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q329
                                                        have q331 := HeckeWeil.Money.payRight _ _ _ q297 _ (HeckeWeil.Money.payLeft _ _ _ q328 _ q330)
                                                        let q332 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (Real.log 1) + HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520000 q11
                                                        have q333 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1000
                                                          (q297 + (q324 + q328) + q313) (q297 + (q332 + q328) + q313) q11 (HeckeWeil.Money.payLeft _ _ _ q313 _ q331)
                                                        have q335 := HeckeWeil.Money.payRight _ _ _ q332 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q303 q49 q267
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q327 q301 q302 q267
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q267)))
                                                        have q336 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q335)
                                                        have q337 := HeckeWeil.Money.payRight _ _ _ q332 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q303 _ q49 q268
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q302 _ q301 q268
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q268)))
                                                        have q338 := HeckeWeil.Money.payLeft _ _ _ q313 _ (HeckeWeil.Money.payRight _ _ _ q297 _ q337)
                                                        let q340 := q49 + (q301 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q268)
                                                        have q341 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760000 q11
                                                        have q342 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q341
                                                        have q343 := HeckeWeil.Money.payRight _ _ _ q297 _ (HeckeWeil.Money.payLeft _ _ _ q340 _ q342)
                                                        let q344 := q299 + q340
                                                        let q345 := q297 + q344
                                                        have q346 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 2000
                                                          (q345 + q313) (q297 + (q332 + q340) + q313) q11 (HeckeWeil.Money.payLeft _ _ _ q313 _ q343)
                                                        have q347 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q17
                                                        have q348 := HeckeWeil.Money.payLeft _ _ _
                                                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q20) _ q347
                                                        have q349 := HeckeWeil.Money.payLeft _ _ _ q312 _ (HeckeWeil.Money.payLeft _ _ _ q308 _ q348)
                                                        have q352 := HeckeWeil.Money.payLeft _ _ _ q312 _
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q308 q20
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q18 q20
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q20)))
                                                        let q353 := HeckeWeil.Money.scale 0 q20
                                                        have q354 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeft _ _ _ q353 _ q347)
                                                        have q355 := HeckeWeil.Money.payRight _ _ _ q345 _ (HeckeWeil.Money.payLeft _ _ _ q312 _ q354)
                                                        let q357 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q296
                                                        let q358 := q357 + q344
                                                        let q359 := q305 + q353
                                                        let q360 := q359 + q308
                                                        let q361 := q360 + q312
                                                        let q362 := q358 + q361
                                                        have q363 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q362
                                                          (q345 + q361) 1 (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q345 _ _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q297 q344 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q296 _ q98)))
                                                        have q364 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q362
                                                          (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q296 + q344 + q361)
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q358 _ q361 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q357 _ q344 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q296 _ q108)))
                                                        have q366 := HeckeWeil.Money.payRight _ _ _ q360 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q116 q311 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q44 _ q41 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q43 _ q206)))
                                                        have q368 := HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q299 _ q340 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q298 _
                                                          (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
                                                        let q369 := q360 + (q311 + q116)
                                                        let q371 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q298
                                                        let q372 := q371 + q340
                                                        have q373 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q5
                                                        have q374 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q373
                                                        have q375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q374
                                                        have q376 := HeckeWeil.Money.payLeft _ _ _ q369 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q375)
                                                        have q377 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q37
                                                        have q378 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q377
                                                        have q379 := HeckeWeil.Money.payRight _ _ _ q360 _ (HeckeWeil.Money.payLeft _ _ _ q116 _ q378)
                                                        let q380 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q372
                                                        have q384 := HeckeWeil.Money.payLeft _ _ _ q117 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q308 q359 q272
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q306 q307 q272
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q272)))
                                                        have q385 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q386 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q385)
                                                        let q387 := HeckeWeil.Money.scale 0 q272
                                                        have q388 := HeckeWeil.Money.payLeft _ _ _ (q359 + (q387 + q307) + q117) _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q386)
                                                        have q389 := HeckeWeil.Money.payLeft _ _ _ q117 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q359 q33
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q307 q34 q387 q33
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33)))
                                                        let q390 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q372
                                                        have q391 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 (HeckeWeil.Money.payRight _ _ _ q390 _ q389)
                                                        let q393 := q359 + (q387 + q34)
                                                        have q394 := HeckeWeil.Money.payLeft _ _ _ (q41 + (HeckeWeil.Money.scale 0 q42 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ q159)
                                                        have q395 := HeckeWeil.Money.payRight _ _ _ q390 _ (HeckeWeil.Money.payRight _ _ _ q393 _ q394)
                                                        have q396 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q395 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q390 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q117 q393 q42 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q116 q39 q42
                                                          (HeckeWeil.Money.payRight _ _ _ q41 _ q163))))
                                                        have q398 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q399 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q398)
                                                        let q400 := q393 + (q216 + q193)
                                                        have q401 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q372 _ q399)
                                                        let q402 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                                        let q403 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q402 + q372 + q400
                                                        have q404 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q403
                                                          (q390 + q400) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q401
                                                        let q405 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q402
                                                        let q406 := q405 + q372
                                                        have q407 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q403
                                                          (q406 + q400) 1 (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q400 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q372 _
                                                          (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q402 _ q200)))
                                                        have q408 := HeckeWeil.Money.payRight _ _ _ q393 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q214 q216 q42
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q44 q192 q42 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q43 _ q42 q162)))
                                                        have q410 := HeckeWeil.Money.payRight _ _ _ q406 _
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 _ _ q393 q37
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 _ q216 q214 q37
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q310 q38 _ q37 q377)))
                                                        let q411 := q310 + HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                        let q412 := q411 + q214
                                                        let q413 := q393 + q412
                                                        have q414 := HeckeWeil.Money.payLeft _ _ _ q413 _
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q372 _ q405 q14
                                                          (@HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q340 _ q371 q14
                                                          (@HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q49 _ _ q14 q300)))
                                                        have q418 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485888000000 q14) _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q302 _ q301 q268
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q268))
                                                        have q419 := HeckeWeil.Money.payRight _ _ _ q405 _ (HeckeWeil.Money.payRight _ _ _ q371 _ q418)
                                                        have q420 := HeckeWeil.Money.payLeft _ _ _ q412 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q359 q272
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q387 q306 q34 q272
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q272)))
                                                        let q421 := q371 + q315
                                                        have q422 := HeckeWeil.Money.payRight _ _ _ (q405 + q421) _ q420
                                                        have q424 := HeckeWeil.Money.payLeaf 0 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 q5
                                                        have q425 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q424
                                                        have q426 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q425
                                                        let q427 := q359 + (q306 + q34)
                                                        let q428 := q427 + q412
                                                        have q429 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q421 _ q426)
                                                        let q431 := HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 q5
                                                        let q432 := HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q431
                                                        let q433 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q432 + q421
                                                        have q434 := HeckeWeil.Money.payRight _ _ _ q433 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q412 q427 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q45 q214 q411 q40 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q41 q192 q44 q40 q167)))
                                                        have q435 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q434 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q433 _ q428 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q421 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q432 _ q234)))
                                                        have q436 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 75482795759870253719299608918944551738015744
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q437 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q431 _ q436)
                                                        have q438 := HeckeWeil.Money.payLeft _ _ _ q428 _ (HeckeWeil.Money.payLeft _ _ _ q421 _ q437)
                                                        let q439 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q431) + q421 + q428
                                                        have q440 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q439
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q432 + q421 + q428) (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0)) q438
                                                        have q441 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q435 (HeckeWeil.Money.payNeg _ _ _ _ q440)
                                                        let q442 := q411 + q45
                                                        let q443 := q427 + q442
                                                        have q444 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q433 + q443) q439 q245 q441
                                                        have q445 := HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 1733 q5
                                                        have q446 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ q445
                                                        have q447 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q446
                                                        have q448 := HeckeWeil.Money.payLeft _ _ _ q443 _ (HeckeWeil.Money.payLeft _ _ _ q421 _ q447)
                                                        have q449 := HeckeWeil.Money.payLeft _ _ _ q442 _
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q308 _ q359 q33
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q307 q34 q306 q33
                                                          (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q33)))
                                                        let q450 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q295) + q421
                                                        have q451 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q452 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q451)
                                                        let q453 := q360 + q442
                                                        have q454 := HeckeWeil.Money.payLeft _ _ _ q453 _ (HeckeWeil.Money.payLeft _ _ _ q421 _ q452)
                                                        let q455 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q295)
                                                        let q456 := q455 + q421
                                                        have q457 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1
                                                          (q450 + q453) (q456 + q453) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q454
                                                        have q458 := HeckeWeil.Money.payLeft _ _ _ q442 _
                                                          (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q359 _ q308 q20
                                                          (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q353 _ q305 q20
                                                          (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q20)))
                                                        have q459 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q457 (HeckeWeil.Money.payRight _ _ _ q456 _ q458)
                                                        have q461 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
                                                        have q462 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payLeft _ _ _ q298 _ q461)
                                                        let q463 := q309 + q442
                                                        have q464 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payRight _ _ _ q455 _ q462)
                                                        have q465 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q466 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q295 _ q465)
                                                        have q467 := HeckeWeil.Money.payLeft _ _ _ q463 _ (HeckeWeil.Money.payLeft _ _ _ q316 _ q466)
                                                        have q468 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q455 + q316 + q463) (q317 + q463) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q467
                                                        have q469 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q310 _ q159)
                                                        have q470 := HeckeWeil.Money.payRight _ _ _ q317 _ (HeckeWeil.Money.payRight _ _ _ q309 _ q469)
                                                        have q471 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q479 := fun (q264 : q11 = q265 → q267 = HeckeWeil.Money.scale 1000 q11 → q268 = -q267 → q17 = q269 → q20 = q270 → q37 = q5 → q272 = q273 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) → q37 ≤ q14 → q268 < q272 → 0 < q5 → q33 < q274 → 1 ≤ HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
                                                          (q275 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q245 ≤ q5) (q276 : q40 = Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q42) (q277 : 0 < q5)
                                                          (q278 : q268 < q272) (q279 : q272 = q273) (q280 : q37 ≤ q14) (q281 : q37 = q5) (q282 : Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q42) (q283 : HeckeWeil.Money.scale 10000
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q284 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) (q285 : Real.log 1 = 0) (q286 : Real.log (Real.exp
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
                                                          (q287 : HeckeWeil.Money.scale 1
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
                                                          (q288 : q20 = q270) (q289 : q17 = q269) (q290 : q268 = -q267) (q291 : q267 = HeckeWeil.Money.scale 1000 q11) (q292 : q11 = q265) (q293 : @LT.lt ℝ _ 0 1) =>
                                                          have q323 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 q322 (HeckeWeil.Money.flipEq _ _ q292) :); have q334 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q326 q333
                                                          (HeckeWeil.Money.weakenEq _ _ q291) :); have q339 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q336) q338 (@HeckeWeil.Money.flipEq q268 _ q290) :);
                                                          have q350 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q346 (HeckeWeil.Money.payRight _ _ _ q345 _ q349) (HeckeWeil.Money.flipEq _ _ q289) :); have q351 := (HeckeWeil.Money.stepLL _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q323 q334) (HeckeWeil.Money.stepLL _ _ _ q339 q350) :); have q356 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q345 _ q352)
                                                          (HeckeWeil.Money.payNeg _ _ _ _ q355) (HeckeWeil.Money.weakenEq _ _ q288) :); have q365 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q363 q364 (@HeckeWeil.Money.flipEq _ _ q287) :);
                                                          have q367 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q358 _ q361 _
                                                          (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q357 _ q344 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q296 _ q108)))
                                                          (HeckeWeil.Money.payRight _ _ _ q358 _ q366) (@HeckeWeil.Money.flipEq _ _ q286) :); have q370 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q369 _ q368) (HeckeWeil.Money.flipEq _ _ q285) :);
                                                          have q381 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q376 (HeckeWeil.Money.payRight _ _ _ q380 _ q379) (HeckeWeil.Money.flipEq _ _ q281) :);
                                                          have q382 := (HeckeWeil.Money.stepLL _ _ _ q367 (HeckeWeil.Money.stepLL _ _ _ q370 q381) :); have q383 := (HeckeWeil.Money.stepLL _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q356 q365) q382 :); have q392 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q380 _ q384) q391
                                                          (HeckeWeil.Money.weakenEq _ _ q279) :); have q397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q396 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q390 q40
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q393 q40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q193 q216 q40 q168)))
                                                          (@HeckeWeil.Money.flipEq q40 _ q276) :); have q409 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q400 q406 _
                                                          (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q393 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q193 q216 _
                                                          (HeckeWeil.Money.payRight _ _ _ q192 _ q207)))) (HeckeWeil.Money.payRight _ _ _ q406 _ q408) q282 :); have q415 := (HeckeWeil.Money.stepLL _ _ _ q409
                                                          (HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q414 q280) :); have q416 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q404 q407 q283) q415 :);
                                                          have q417 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q392 q397) q416 :); have q423 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (HeckeWeil.Money.payLeft _ _ _ q413 _ q419) q422 q278 :); have q430 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996209424573684205986249738560513818008485887998267 _) q429 q277 :);
                                                          have q478 := (fun (q294 : q33 < q274) => have q460 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q450 _ q449) q459 q294 :);
                                                          have q472 := (q264 q292 q291 q290 q289 q288 q281 q279 q284 q280 q278 q277 q294 :); have q473 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _
                                                          (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q471 2) q293 q472 :);
                                                          have q474 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q464 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q468 q470) q473 :); have q475 := (HeckeWeil.Money.stepLT _ _ _
                                                          (HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q448 q275) (HeckeWeil.Money.stepTL _ _ _ q460 q474) :); have q476 := (HeckeWeil.Money.stepTT _ _ _
                                                          (HeckeWeil.Money.stepTT _ _ _ q423 q430) q475 :); have q477 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q351 q383) (HeckeWeil.Money.stepTT _ _ _ q417 q476) :);
                                                          (HeckeWeil.Money.crash _ q477 :) :); (HeckeWeil.Money.refuteLt _ _ q478 :)
                                                        let q493 := HeckeWeil.Money.scale 886200000 q5
                                                        let q494 := HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q493
                                                        let q495 := HeckeWeil.Money.scale 6931 1 + q494
                                                        let q496 := HeckeWeil.Money.scale 8862 q267
                                                        have q497 := HeckeWeil.Money.payLeft _ _ _ q496 _ (HeckeWeil.Money.payLeaf 0 886200000 q14)
                                                        have q498 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724000 q11) _ q497
                                                        let q499 := HeckeWeil.Money.scale 8862 q268
                                                        let q500 := HeckeWeil.Money.scale 8862 q17
                                                        let q501 := q500 + HeckeWeil.Money.scale 8862 q20
                                                        let q502 := HeckeWeil.Money.scale 8862 q272
                                                        let q503 := HeckeWeil.Money.scale 8862 q33
                                                        let q504 := HeckeWeil.Money.scale 886200000 q37
                                                        let q505 := q502 + (q503 + q504)
                                                        let q506 := q499 + q501 + q505
                                                        have q507 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q495 _ q498)
                                                        let q508 := q49 + q496
                                                        let q509 := HeckeWeil.Money.scale 17724000 q11 + q508
                                                        let q510 := q495 + q509
                                                        let q511 := HeckeWeil.Money.scale 17724000 q11 + (HeckeWeil.Money.scale 886200000 q14 + q496)
                                                        have q512 := HeckeWeil.Money.payScale 8862000 100 (q510 + q506) (q495 + q511 + q506) q14 q507
                                                        have q513 := HeckeWeil.Money.payLeft _ _ _ q506 _ (@HeckeWeil.Money.payRight 8862000 q509 _ q495 q11 (@HeckeWeil.Money.payLeft 8862000 _ _ q508 q11
                                                          (@HeckeWeil.Money.payLeaf 17724000 8862000 q11)))
                                                        have q515 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeaf 0 8862 q267)
                                                        have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 26586000 q11) _ q515
                                                        have q517 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q495 _ q516)
                                                        let q518 := q49 + q327
                                                        have q519 := HeckeWeil.Money.payLeft _ _ _ q518 _ (HeckeWeil.Money.payLeaf 26586000 8862000 q11)
                                                        have q520 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q495 _ q519)
                                                        have q521 := HeckeWeil.Money.payScale 8862 1000 (q495 + (HeckeWeil.Money.scale 26586000 q11 + q518) + q506) (q495 + (HeckeWeil.Money.scale 35448000 q11 + q518) + q506) q11 q520
                                                        have q523 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448000 q11) _ q515
                                                        have q524 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payRight _ _ _ q495 _ q523)
                                                        let q525 := q495 + (HeckeWeil.Money.scale 35448000 q11 + q508)
                                                        have q526 := HeckeWeil.Money.payRight _ _ _ q525 _ (@HeckeWeil.Money.payLeft 8862 _ _ q505 q268 (@HeckeWeil.Money.payLeft 8862 q499 _ q501 q268
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q268)))
                                                        let q529 := HeckeWeil.Money.scale 17724 q268
                                                        let q530 := q529 + q501 + q505
                                                        have q531 := HeckeWeil.Money.payLeft _ _ _ q530 _ (@HeckeWeil.Money.payRight 17724000 q509 _ q495 q11 (@HeckeWeil.Money.payLeft 17724000 _ _ q508 q11
                                                          (@HeckeWeil.Money.payLeaf 17724000 17724000 q11)))
                                                        have q532 := HeckeWeil.Money.payScale 8862 2000 (q510 + q530) (q525 + q530) q11 q531
                                                        have q533 := HeckeWeil.Money.payLeft _ _ _ q505 _ (@HeckeWeil.Money.payRight 8862 q501 _ q529 q17 (@HeckeWeil.Money.payLeft 8862 q500 _ _ q17 (@HeckeWeil.Money.payLeaf 8862 8862 q17)))
                                                        let q535 := HeckeWeil.Money.scale 17724 q17
                                                        have q536 := HeckeWeil.Money.payRight _ _ _ q535 _ (HeckeWeil.Money.payLeaf 0 8862 q20)
                                                        have q537 := HeckeWeil.Money.payLeft _ _ _ q505 _ (HeckeWeil.Money.payRight _ _ _ q529 _ q536)
                                                        have q538 := HeckeWeil.Money.payLeft _ _ _ q505 _ (@HeckeWeil.Money.payRight 8862 _ _ q529 q17 (@HeckeWeil.Money.payLeft 8862 q500 q535 q353 q17
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q17)))
                                                        have q539 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q510 _ q538)
                                                        have q541 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 886200000 q5)
                                                        have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q541
                                                        let q543 := q500 + q353
                                                        let q544 := q529 + q543
                                                        have q545 := HeckeWeil.Money.payLeft _ _ _ (q544 + q505) _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q542)
                                                        have q546 := HeckeWeil.Money.payRight _ _ _ q544 _ (@HeckeWeil.Money.payRight 886200000 _ _ q502 q37 (@HeckeWeil.Money.payRight 886200000 q504 _ q503 q37
                                                          (@HeckeWeil.Money.payLeaf 886200000 886200000 q37)))
                                                        let q547 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q509
                                                        let q550 := HeckeWeil.Money.scale 1772400000 q37
                                                        have q551 := HeckeWeil.Money.payLeft _ _ _ (q503 + q550) _ (HeckeWeil.Money.payLeaf 0 8862 q272)
                                                        have q552 := HeckeWeil.Money.payRight _ _ _ q547 _ (HeckeWeil.Money.payRight _ _ _ q544 _ q551)
                                                        have q553 := HeckeWeil.Money.payLeaf 27724 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q553)
                                                        have q555 := HeckeWeil.Money.payLeft _ _ _ (q544 + (q387 + (q503 + q550))) _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q554)
                                                        have q556 := HeckeWeil.Money.payRight _ _ _ q544 _ (@HeckeWeil.Money.payRight 8862 _ _ q387 q33 (@HeckeWeil.Money.payLeft 8862 q503 _ q550 q33
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q33)))
                                                        let q557 := HeckeWeil.Money.scale 36586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                                        let q558 := HeckeWeil.Money.scale 6931 1 + q557 + q509
                                                        have q559 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q555 (HeckeWeil.Money.payRight _ _ _ q558 _ q556)
                                                        let q561 := HeckeWeil.Money.scale 17724 q33
                                                        let q562 := q561 + q550
                                                        let q563 := q544 + (q387 + q562)
                                                        have q564 := HeckeWeil.Money.payLeft _ _ _ q557 _ (HeckeWeil.Money.payLeaf 0 6931 1)
                                                        have q565 := HeckeWeil.Money.payLeft _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q564)
                                                        let q566 := HeckeWeil.Money.scale 0 1 + q557 + q509 + q563
                                                        have q567 := HeckeWeil.Money.payScale 1 6931 q566 (q558 + q563) 1 q565
                                                        have q568 := HeckeWeil.Money.payLeaf 36586 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q569 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q568)
                                                        have q570 := HeckeWeil.Money.payLeft _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q569)
                                                        let q571 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127)
                                                        let q572 := q571 + q509
                                                        have q573 := HeckeWeil.Money.payScale 1 10000 q566 (q572 + q563) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q570
                                                        have q574 := HeckeWeil.Money.payRight _ _ _ q544 _ (@HeckeWeil.Money.payRight 886200000 _ q562 q387 q37 (@HeckeWeil.Money.payRight 886200000 q504 q550 q561 q37
                                                          (@HeckeWeil.Money.payLeaf 886200000 886200000 q37)))
                                                        let q577 := q571 + q511
                                                        have q578 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payLeaf 8862 8862 q268)
                                                        let q579 := q561 + q504
                                                        have q580 := HeckeWeil.Money.payLeft _ _ _ (q387 + q579) _ q578
                                                        let q582 := q499 + q543
                                                        have q583 := HeckeWeil.Money.payLeft _ _ _ (q582 + (q502 + q579)) _ (@HeckeWeil.Money.payLeft 886200000 q571 _ q511 q5 (@HeckeWeil.Money.payRight 886200000 _ _ _ q5
                                                          (@HeckeWeil.Money.payRight 886200000 q127 q493 _ q5 (HeckeWeil.Money.payLeaf 0 886200000 q5))))
                                                        have q585 := HeckeWeil.Money.payRight _ _ _ q582 _ (@HeckeWeil.Money.payRight 8862 _ q579 q502 q33 (@HeckeWeil.Money.payLeft 8862 q503 q561 q504 q33
                                                          (@HeckeWeil.Money.payLeaf 8862 8862 q33)))
                                                        let q586 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q493) + q511
                                                        have q587 := HeckeWeil.Money.payLeaf 46586 8862 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q588 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q587)
                                                        let q589 := q582 + q505
                                                        have q590 := HeckeWeil.Money.payLeft _ _ _ q589 _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q588)
                                                        let q591 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q493) + q511
                                                        have q592 := HeckeWeil.Money.payScale 8862 1 (q586 + q589) (q591 + q589) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q590
                                                        have q593 := HeckeWeil.Money.payRight _ _ _ q591 _ (@HeckeWeil.Money.payLeft 8862 q582 _ q505 q20 (@HeckeWeil.Money.payRight 8862 q543 q501 q499 q20
                                                          (@HeckeWeil.Money.payRight 8862 q353 _ q500 q20 (HeckeWeil.Money.payLeaf 0 8862 q20))))
                                                        have q595 := HeckeWeil.Money.payLeaf 27724 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q596 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q493 _ q595)
                                                        have q597 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q596)
                                                        have q598 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q494 + q511 + q506) (q591 + q506) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q597
                                                        have q604 := fun (q480 : q11 = q265) (q481 : q267 = HeckeWeil.Money.scale 1000 q11) (q482 : q268 = -q267) (q483 : q17 = q269) (q484 : q20 = q270) (q485 : q37 = q5) (q486 : q272 = q273)
                                                          (q487 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q488 : q37 ≤ q14) (q489 : q268 < q272) (q490 : 0 < q5)
                                                          (q491 : q33 < q274) => have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q512 q513 (HeckeWeil.Money.flipEq _ _ q480) :); have q522 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q517 q521
                                                          (HeckeWeil.Money.weakenEq _ _ q481) :); have q527 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q524) q526 (@HeckeWeil.Money.flipEq q268 _ q482) :);
                                                          have q528 := (HeckeWeil.Money.stepLL _ _ _ q514 (HeckeWeil.Money.stepLL _ _ _ q522 q527) :); have q534 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q532
                                                          (HeckeWeil.Money.payRight _ _ _ q510 _ q533) (HeckeWeil.Money.flipEq _ _ q483) :); have q540 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q510 _ q537) q539
                                                          (HeckeWeil.Money.weakenEq _ _ q484) :); have q548 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 (HeckeWeil.Money.payRight _ _ _ q547 _ q546) (HeckeWeil.Money.flipEq _ _ q485) :);
                                                          have q549 := (HeckeWeil.Money.stepLL _ _ _ q534 (HeckeWeil.Money.stepLL _ _ _ q540 q548) :); have q560 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q552 q559
                                                          (HeckeWeil.Money.weakenEq _ _ q486) :); have q575 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q572 _ q574) (@HeckeWeil.Money.payLeft 886200000 q572 _ _ q14
                                                          (@HeckeWeil.Money.payRight 886200000 q509 q511 q571 q14 q498)) q488 :); have q576 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q567 q573 q487) q575 :);
                                                          have q581 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q577 _ q580) (@HeckeWeil.Money.payRight 8862 _ _ q577 q272 (@HeckeWeil.Money.payRight 8862 _ _ _ q272
                                                          (@HeckeWeil.Money.payLeft 8862 q387 q502 q579 q272 (HeckeWeil.Money.payLeaf 0 8862 q272)))) q489 :); have q584 := (HeckeWeil.Money.payLt _ _ _ _ _ _
                                                          (@HeckeWeil.Money.payZero 886200000 _) q583 q490 :); have q594 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q586 _ q585)
                                                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ q592 q593) q491 :); have q603 := (fun (q492 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                          have q599 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q598 (@HeckeWeil.Money.payLeft 6931 _ _ q506 _ (@HeckeWeil.Money.payLeft 6931 _ q495 q511 _ (@HeckeWeil.Money.payLeft 6931 _ _ q494 _
                                                          (HeckeWeil.Money.payLeaf 0 6931 1)))) q492 :); have q600 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q581 q584) (HeckeWeil.Money.stepTT _ _ _ q594 q599) :);
                                                          have q601 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q560 q576) q600 :); have q602 := (HeckeWeil.Money.stepLT _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q528 q549) q601 :); (HeckeWeil.Money.crash _ q602 :) :); (HeckeWeil.Money.refuteLt _ _ q603 :)
                                                        have q605 := HeckeWeil.Money.DB.evenPos _ 1000 (HeckeWeil.Money.DB.evenPos _ 100 q152)
                                                        have q606 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q266) q605
                                                        have q607 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 2000 :)
                                                        have q608 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q9) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                                        have q609 := HeckeWeil.Money.NormLemma.tr _ _ _ q608 (HeckeWeil.Money.NormLemma.rpnat q9 99)
                                                        have q610 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q9 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q609
                                                        have q611 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q610 (HeckeWeil.Money.NormLemma.qp_nat 1999)
                                                        have q612 := HeckeWeil.Money.NormLemma.tr _ _ _ q611 (HeckeWeil.Money.NormLemma.rpnat q10 1999)
                                                        let q613 := Param.X p ^ 100
                                                        have q614 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q613 (Nat.cast (OfNat.ofNat (nat_lit 2000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2000) q612
                                                        have q615 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q614)
                                                        have q616 := HeckeWeil.Money.NormLemma.tr _ _ _ q615 (HeckeWeil.Money.NormLemma.ti1' q19)
                                                        have q617 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 3000 :)
                                                        have q618 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q613 (Nat.cast (OfNat.ofNat (nat_lit 3000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 3000)
                                                          (@HeckeWeil.Money.NormLemma.tr _ _ q24 (@HeckeWeil.Money.NormLemma.co₂ _ q613 q10 _ _ q610 (@HeckeWeil.Money.NormLemma.qp_nat 2999)) (@HeckeWeil.Money.NormLemma.rpnat q10 2999))
                                                        have q619 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q618)
                                                        have q620 := HeckeWeil.Money.NormLemma.tr _ _ _ q619 (HeckeWeil.Money.NormLemma.ti1' q27)
                                                        have q621 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q617 q620)
                                                        have q622 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q607 q616) q621
                                                        have q623 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) q622
                                                        have q624 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000 :)
                                                        have q625 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q613 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000)
                                                          (@HeckeWeil.Money.NormLemma.tr _ _ q266 (@HeckeWeil.Money.NormLemma.co₂ _ q613 q10 _ _ q610 (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat q10 999))
                                                        have q626 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q625)
                                                        have q627 := HeckeWeil.Money.NormLemma.tr _ _ _ q626 (HeckeWeil.Money.NormLemma.ti1' (q266⁻¹))
                                                        have q628 := HeckeWeil.Money.Translate.r_le q3 _ _ _ q623 (HeckeWeil.Money.NormLemma.tr _ _ _ q624 q627)
                                                        have q630 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q266) (HeckeWeil.Money.DB.evenNN q10 500)
                                                        have q632 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
                                                        have q635 := HeckeWeil.Money.payRight _ _ _ q29 _
                                                          (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q141 _ q34 q31
                                                          (@HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31))
                                                        have q636 := HeckeWeil.Money.payRight _ _ _ q258 _ (HeckeWeil.Money.payLeft _ _ _ q243 _ q635)
                                                        have q641 := fun (q637 : 0 < q271) => have q640 := (fun (q638 : q32 ≤ 0) => have q639 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 1 0 q32) q638 :);
                                                          (HeckeWeil.Money.absurdLe _ _ q639 q637 :) :); (HeckeWeil.Money.refuteLe _ _ q640 :)
                                                        let q645 := HeckeWeil.Money.scale 2 q19
                                                        let q647 := HeckeWeil.Money.scale 2 q30
                                                        have q648 := HeckeWeil.Money.payLeft _ _ _ (q647 + HeckeWeil.Money.scale 0 q32) _ (HeckeWeil.Money.payLeaf 2 2 q19)
                                                        have q649 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q32) _ (HeckeWeil.Money.payLeaf 2 2 q30)
                                                        have q650 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q19) _ q649
                                                        have q652 := HeckeWeil.Money.payScale 1 2 (q645 + (HeckeWeil.Money.scale 4 q30 + HeckeWeil.Money.scale 0 q32))
                                                          (HeckeWeil.Money.scale 4 q19 + (HeckeWeil.Money.scale 4 q30 + HeckeWeil.Money.scale 0 q32)) q19 (@HeckeWeil.Money.payLeft 2 q645 _ _ q19 (HeckeWeil.Money.payLeaf 2 2 q19))
                                                        have q653 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q30) _ (HeckeWeil.Money.payLeaf 0 1 q32)
                                                        have q658 := fun (q643 : q32 = q32) (q644 : q645 ≤ q32) => have q651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q645 q32
                                                          (@HeckeWeil.Money.payRight 2 _ _ q647 q32 (@HeckeWeil.Money.payLeaf 0 2 q32))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q648 q650) (HeckeWeil.Money.weakenEq _ _ q643) :);
                                                          have q654 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q652 (HeckeWeil.Money.payRight _ _ _ q645 _ q653) q644 :); have q657 := (fun (q646 : q647 < q32) =>
                                                          have q655 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q30 (@HeckeWeil.Money.payRight 2 _ _ q645 q30 (@HeckeWeil.Money.payLeft 2 q647 _ _ q30
                                                          (HeckeWeil.Money.payLeaf 2 2 q30)))) (@HeckeWeil.Money.payRight 1 _ _ q645 q32 (@HeckeWeil.Money.payRight 1 _ _ q647 q32 (@HeckeWeil.Money.payLeaf 1 1 q32))) q646 :);
                                                          have q656 := (HeckeWeil.Money.stepLT _ _ _ q651 (HeckeWeil.Money.stepLT _ _ _ q654 q655) :); (HeckeWeil.Money.crash _ q656 :) :); (HeckeWeil.Money.refuteLt _ _ q657 :)
                                                        have q664 := fun (q659 : q274 ≤ q33) (q660 : 0 < q32) => have q663 := (fun (q661 : q32 < q645) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q32 q33
                                                          (HeckeWeil.Money.Bridge.right q32) _ q645 q274 (@HeckeWeil.Money.Bridge.dyadic _ q19 q20 (@HeckeWeil.Money.Bridge.right q19) 1) q660 q661) q659 :);
                                                          (HeckeWeil.Money.refuteLt _ _ q663 :)
                                                        have q668 := HeckeWeil.Money.payLeft _ _ _ q51 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q12 _ q461)
                                                        let q669 := q36 + q243
                                                        have q670 := HeckeWeil.Money.payLeft _ _ _ q669 _ (HeckeWeil.Money.payRight _ _ _ q257 _ q668)
                                                        have q671 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999923859778707238493169289151339497272077451264 1179418683747972714364056389358508620906496
                                                          (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q672 := HeckeWeil.Money.payRight _ _ _
                                                          (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
                                                          (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q6 _ q671)
                                                        have q673 := HeckeWeil.Money.payLeft _ _ _ q669 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q672)
                                                        have q674 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q257 + q52 + q669) (q53 + q669) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q673
                                                        have q675 := HeckeWeil.Money.payLeft _ _ _ q45 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ q159)
                                                        have q676 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q675)
                                                        let q690 := HeckeWeil.Money.scale 1772400000 q5
                                                        let q691 := HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q690
                                                        let q692 := HeckeWeil.Money.scale 6931 1 + q691
                                                        have q693 := HeckeWeil.Money.payLeft _ _ _ q535 _ (HeckeWeil.Money.payLeaf 0 1772400000 q14)
                                                        have q694 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 53172000 q11) _ q693
                                                        let q695 := HeckeWeil.Money.scale 17724 q25
                                                        let q696 := q695 + HeckeWeil.Money.scale 17724 q28
                                                        let q697 := HeckeWeil.Money.scale 17724 q20 + q696
                                                        let q698 := HeckeWeil.Money.scale 17724 q31 + q562
                                                        let q699 := q697 + q698
                                                        have q700 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q692 _ q694)
                                                        let q701 := q49 + q535
                                                        let q702 := HeckeWeil.Money.scale 53172000 q11 + q701
                                                        let q703 := q692 + q702
                                                        let q704 := HeckeWeil.Money.scale 53172000 q11 + (HeckeWeil.Money.scale 1772400000 q14 + q535)
                                                        have q705 := HeckeWeil.Money.payScale 17724000 100 (q703 + q699) (q692 + q704 + q699) q14 q700
                                                        have q706 := HeckeWeil.Money.payLeft _ _ _ q699 _ (@HeckeWeil.Money.payRight 17724000 q702 _ q692 q11 (@HeckeWeil.Money.payLeft 17724000 _ _ q701 q11
                                                          (@HeckeWeil.Money.payLeaf 53172000 17724000 q11)))
                                                        have q708 := HeckeWeil.Money.payRight _ _ _ q49 _ (HeckeWeil.Money.payLeaf 0 17724 q17)
                                                        have q709 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 70896000 q11) _ q708
                                                        have q710 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q692 _ q709)
                                                        let q711 := q49 + q63
                                                        have q712 := HeckeWeil.Money.payLeft _ _ _ q711 _ (HeckeWeil.Money.payLeaf 70896000 35448000 q11)
                                                        have q713 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q692 _ q712)
                                                        have q714 := HeckeWeil.Money.payScale 17724 2000 (q692 + (HeckeWeil.Money.scale 70896000 q11 + q711) + q699) (q692 + (HeckeWeil.Money.scale 106344000 q11 + q711) + q699) q11 q713
                                                        have q716 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 106344000 q11) _ q708
                                                        have q717 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payRight _ _ _ q692 _ q716)
                                                        let q718 := q692 + (HeckeWeil.Money.scale 106344000 q11 + q701)
                                                        have q719 := HeckeWeil.Money.payRight _ _ _ q718 _ (@HeckeWeil.Money.payLeft 17724 q697 _ q698 q20 (@HeckeWeil.Money.payLeft 17724 _ _ q696 q20
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q20)))
                                                        let q722 := HeckeWeil.Money.scale 35448 q20
                                                        let q723 := q722 + q696
                                                        let q724 := q723 + q698
                                                        have q725 := HeckeWeil.Money.payLeft _ _ _ q724 _ (@HeckeWeil.Money.payRight 53172000 q702 _ q692 q11 (@HeckeWeil.Money.payLeft 53172000 _ _ q701 q11
                                                          (@HeckeWeil.Money.payLeaf 53172000 53172000 q11)))
                                                        have q726 := HeckeWeil.Money.payScale 17724 3000 (q703 + q724) (q718 + q724) q11 q725
                                                        have q727 := HeckeWeil.Money.payLeft _ _ _ q698 _ (@HeckeWeil.Money.payRight 17724 q696 _ q722 q25 (@HeckeWeil.Money.payLeft 17724 q695 _ _ q25
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q25)))
                                                        have q729 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 35448 q25) _ (HeckeWeil.Money.payLeaf 0 17724 q28)
                                                        have q730 := HeckeWeil.Money.payLeft _ _ _ q698 _ (HeckeWeil.Money.payRight _ _ _ q722 _ q729)
                                                        have q731 := HeckeWeil.Money.payLeft _ _ _ q698 _ (@HeckeWeil.Money.payRight 17724 _ _ q722 q25 (@HeckeWeil.Money.payLeft 17724 q695 _ q93 q25
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q25)))
                                                        have q732 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q703 _ q731)
                                                        have q734 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1772400000 q5)
                                                        have q735 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q734
                                                        let q736 := q722 + (q695 + q93)
                                                        have q737 := HeckeWeil.Money.payLeft _ _ _ (q736 + q698) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q735)
                                                        have q738 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17724 q31) _ (@HeckeWeil.Money.payRight 1772400000 q550 _ q561 q37
                                                          (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q37))
                                                        let q739 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 45448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127) + q702
                                                        have q740 := HeckeWeil.Money.payRight _ _ _ q739 _ (HeckeWeil.Money.payRight _ _ _ q736 _ q738)
                                                        have q743 := HeckeWeil.Money.payLeft _ _ _ (q561 + HeckeWeil.Money.scale 3544800000 q37) _ (HeckeWeil.Money.payLeaf 0 17724 q31)
                                                        have q744 := HeckeWeil.Money.payRight _ _ _ q739 _ (HeckeWeil.Money.payRight _ _ _ q736 _ q743)
                                                        have q745 := HeckeWeil.Money.payLeaf 45448 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q746 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q745)
                                                        let q747 := q141 + (q561 + HeckeWeil.Money.scale 3544800000 q37)
                                                        have q748 := HeckeWeil.Money.payLeft _ _ _ (q736 + q747) _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q746)
                                                        have q749 := HeckeWeil.Money.payLeft _ _ _ q747 _ (@HeckeWeil.Money.payRight 17724 _ q696 q722 q28 (@HeckeWeil.Money.payRight 17724 q93 _ q695 q28
                                                          (HeckeWeil.Money.payLeaf 0 17724 q28)))
                                                        let q750 := HeckeWeil.Money.scale 63172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127
                                                        let q751 := HeckeWeil.Money.scale 6931 1 + q750 + q702
                                                        have q752 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q748 (HeckeWeil.Money.payRight _ _ _ q751 _ q749)
                                                        let q754 := q723 + q747
                                                        let q755 := HeckeWeil.Money.scale 0 1 + q750 + q702 + q754
                                                        have q756 := HeckeWeil.Money.payScale 1 6931 q755 (q751 + q754) 1 (@HeckeWeil.Money.payLeft 6931 _ q751 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q702 _
                                                          (@HeckeWeil.Money.payLeft 6931 _ _ q750 _ (HeckeWeil.Money.payLeaf 0 6931 1))))
                                                        have q757 := HeckeWeil.Money.payLeaf 63172 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q758 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q757)
                                                        have q759 := HeckeWeil.Money.payLeft _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q702 _ q758)
                                                        let q760 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 73172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q127)
                                                        let q761 := q760 + q702
                                                        have q762 := HeckeWeil.Money.payScale 1 10000 q755 (q761 + q754) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q759
                                                        have q763 := HeckeWeil.Money.payRight _ _ _ q723 _ (@HeckeWeil.Money.payRight 1772400000 q562 _ q141 q37 (@HeckeWeil.Money.payRight 1772400000 q550 _ q561 q37
                                                          (@HeckeWeil.Money.payLeaf 1772400000 1772400000 q37)))
                                                        let q766 := q141 + q562
                                                        let q767 := q723 + q766
                                                        have q768 := HeckeWeil.Money.payLeft _ _ _ q767 _ (@HeckeWeil.Money.payLeft 1772400000 q760 _ q704 q5 (@HeckeWeil.Money.payRight 1772400000 _ _ _ q5
                                                          (@HeckeWeil.Money.payRight 1772400000 q127 q690 _ q5 (HeckeWeil.Money.payLeaf 0 1772400000 q5))))
                                                        have q770 := HeckeWeil.Money.payLeaf 55448 17724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q771 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q690 _ q770)
                                                        let q772 := q697 + q766
                                                        have q773 := HeckeWeil.Money.payLeft _ _ _ q772 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q771)
                                                        let q774 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q690) + q704
                                                        let q775 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 73172 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q690) + q704
                                                        have q776 := HeckeWeil.Money.payScale 17724 1 (q774 + q772) (q775 + q772) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q773
                                                        have q777 := HeckeWeil.Money.payLeft _ _ _ q766 _ (@HeckeWeil.Money.payLeft 17724 _ q722 q696 q20 (@HeckeWeil.Money.payLeaf 17724 17724 q20))
                                                        have q778 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q776 (HeckeWeil.Money.payRight _ _ _ q775 _ q777)
                                                        have q779 := HeckeWeil.Money.payRight _ _ _ q697 _ (@HeckeWeil.Money.payRight 17724 q562 _ q141 q33 (@HeckeWeil.Money.payLeft 17724 q561 _ q550 q33
                                                          (@HeckeWeil.Money.payLeaf 17724 17724 q33)))
                                                        have q781 := HeckeWeil.Money.payRight _ _ _ q697 _ (@HeckeWeil.Money.payLeft 17724 q141 _ q562 q31 (HeckeWeil.Money.payLeaf 0 17724 q31))
                                                        have q782 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q776 (HeckeWeil.Money.payRight _ _ _ q775 _ q781)
                                                        have q784 := HeckeWeil.Money.payLeaf 45448 27724 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
                                                        have q785 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q690 _ q784)
                                                        have q786 := HeckeWeil.Money.payLeft _ _ _ q699 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q785)
                                                        have q787 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q691 + q704 + q699) (q775 + q699) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q786
                                                        have q793 := fun (q677 : q11 = q265) (q678 : q17 = q269) (q679 : q20 = q270) (q680 : q25 = HeckeWeil.Money.scale 3000 q11) (q681 : q28 = -q25) (q682 : q37 = q5) (q683 : q31 = Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0) + q28) (q684 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q685 : q37 ≤ q14)
                                                          (q686 : 0 < q5) (q687 : q274 ≤ q33) (q688 : q33 ≤ HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31) =>
                                                          have q707 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q705 q706 (HeckeWeil.Money.flipEq _ _ q677) :); have q715 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q710 q714
                                                          (HeckeWeil.Money.weakenEq _ _ q678) :); have q720 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q717) q719 (HeckeWeil.Money.flipEq _ _ q679) :);
                                                          have q721 := (HeckeWeil.Money.stepLL _ _ _ q707 (HeckeWeil.Money.stepLL _ _ _ q715 q720) :); have q728 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q726
                                                          (HeckeWeil.Money.payRight _ _ _ q703 _ q727) (HeckeWeil.Money.flipEq _ _ q680) :); have q733 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q703 _ q730) q732
                                                          (@HeckeWeil.Money.weakenEq q28 _ q681) :); have q741 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q737 q740 (HeckeWeil.Money.flipEq _ _ q682) :);
                                                          have q742 := (HeckeWeil.Money.stepLL _ _ _ q728 (HeckeWeil.Money.stepLL _ _ _ q733 q741) :); have q753 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q744 q752
                                                          (@HeckeWeil.Money.weakenEq q31 _ q683) :); have q764 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q761 _ q763)
                                                          (@HeckeWeil.Money.payLeft 1772400000 q761 _ _ q14 (@HeckeWeil.Money.payRight 1772400000 q702 q704 q760 q14 q694)) q685 :); have q765 := (HeckeWeil.Money.stepTL _ _ _
                                                          (HeckeWeil.Money.payLt _ _ _ _ _ _ q756 q762 q684) q764 :); have q769 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1772400000 _) q768 q686 :);
                                                          have q780 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q778 (HeckeWeil.Money.payRight _ _ _ q774 _ q779) q687 :); have q783 := (HeckeWeil.Money.payLe _ _ _ _ _ _
                                                          (HeckeWeil.Money.payRight _ _ _ q774 _ q779) q782 q688 :); have q792 := (fun (q689 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
                                                          have q788 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q787 (@HeckeWeil.Money.payLeft 6931 _ _ q699 _ (@HeckeWeil.Money.payLeft 6931 _ q692 q704 _ (@HeckeWeil.Money.payLeft 6931 _ _ q691 _
                                                          (HeckeWeil.Money.payLeaf 0 6931 1)))) q689 :); have q789 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q769 q780) (HeckeWeil.Money.stepLT _ _ _ q783 q788) :);
                                                          have q790 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q753 q765) q789 :); have q791 := (HeckeWeil.Money.stepLT _ _ _
                                                          (HeckeWeil.Money.stepLL _ _ _ q721 q742) q790 :); (HeckeWeil.Money.crash _ q791 :) :); (HeckeWeil.Money.refuteLt _ _ q792 :)
                                                        have q800 := fun (q1 : (¬q3 ≤ 1 / Param.P p ^ 1000 :)) => have q629 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q628 q1) :);
                                                          have q631 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.stepLT _ _ _ q630 q629) :); have q633 := (HeckeWeil.Money.protectCut _ q479 (HeckeWeil.Money.protectCut _ q604)
                                                          (@HeckeWeil.Money.Bridge.tangent _ q5 q40 (@HeckeWeil.Money.Bridge.right q5) 128 (HeckeWeil.Money.DB.mulPP _ _ q179 q187)) q188 (HeckeWeil.Money.DB.mulPP _ _ q179 q187)
                                                          (HeckeWeil.Money.DB.logPosLt _ _ q606 q629) q631 q219 (HeckeWeil.Money.DB.rpLog _ _ _ q129 q130) (@HeckeWeil.Money.DB.logPosLe _ q4
                                                          (@Real.exp_pos _) q186) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower Real.log_one (@Real.log_exp _) q632 (Real.log_inv q16) (HeckeWeil.Money.DB.powLog q10 2000)
                                                          (Real.log_inv q266) (HeckeWeil.Money.DB.powLog q10 1000) (HeckeWeil.Money.DB.powLog q9 100) HeckeWeil.Money.DB.onePos :); have q634 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q262
                                                          (HeckeWeil.Money.payRight _ _ _ q256 _ q263) q633 :); have q642 := (HeckeWeil.Money.protectCut _ q641 (HeckeWeil.Money.stepLT _ _ _ q630 q629) :);
                                                          have q665 := (HeckeWeil.Money.protectCut _ q658 (HeckeWeil.Money.NormLemma.rr q32) (HeckeWeil.Money.protectCut _ q664 q633 q642) :); have q666 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
                                                          (HeckeWeil.Money.Bridge.right q32) _ q647 _ (@HeckeWeil.Money.Bridge.dyadic _ q30 q31 (@HeckeWeil.Money.Bridge.right q30) 1) q642 q665 :);
                                                          have q667 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q256 _ q263) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q259 q636) q666 :);
                                                          have q794 := (HeckeWeil.Money.protectCut _ q793 (HeckeWeil.Money.DB.powLog q9 100) (HeckeWeil.Money.DB.powLog q10 2000) (Real.log_inv q16) (HeckeWeil.Money.DB.powLog q10 3000)
                                                          (Real.log_inv q24) (HeckeWeil.Money.DB.rpLog _ _ _ q129 q130) (HeckeWeil.Money.DB.mulLogP _ _ q155) HeckeWeil.Money.LogConst.lower q219
                                                          (HeckeWeil.Money.DB.mulPP _ _ q179 q187) q633 q666 :); have q795 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log
                                                          (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q471 2) HeckeWeil.Money.DB.onePos q794 :); have q796 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q670
                                                          (HeckeWeil.Money.payPlus _ _ _ _ _ _ q674 q676) q795 :); have q797 := (HeckeWeil.Money.stepLL _ _ _ q634 (HeckeWeil.Money.stepLL _ _ _ q667 q796) :);
                                                          have q798 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q228 q251) q797 :); have q799 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q88 q134)
                                                          (HeckeWeil.Money.stepTT _ _ _ q222 q798) :); (HeckeWeil.Money.crash _ q799 :)
                                                        exact Classical.byContradiction q800)
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end StarsV
end OAI.NumberTheory.ShaFiniteness.Edge

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Bridge.Catalog
public import OAI.NumberTheory.ShaAV.Bridge.Branch

/-!
# Term tables for each job

Adapted from `ShaFiniteness.Spec.{Terms,Heights}`. Each job uses
all ordinary points and one switch point, as horizontal points on
twists. Combine the ordinary points into a vertical point on the same
twist as the switch point. Ordinary terms also allow scaling and
vertical torsion-offsetting, as specified by rows of the encoding.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

variable {X : AV} {F : Amb} {d : X.Defined F}
variable {S : Finset Nat.Primes} {u : ParamV} {p : Nat.Primes} {m : Mark X u}
variable {K : Amb}

def Job.restrict (j : Job u) : Option (Fin u.d) → Requests u
  | none => .inr j
  | some i => .inl i

namespace Catalog

variable (C : Catalog d S p m)

def twist (i : Requests u) : Twist (X.auto d) := C.T.scale (scale i)

def ordinary (r : Row u) : Term (X.auto d) where
  T := (C.twist (.inl r.i)).scale r.c
  hor := r.c • C.point (.inl r.i)
  ver := r.c • C.point (.inl r.i) + mark m r.t

def fekete (j : Job u) : Term (X.auto d) where
  T := C.twist (.inr j)
  hor := C.point (.inr j)
  ver := ∑ i, j.edge i • C.point (.inl i)

def terms (j : Job u) : u.Index → Term (X.auto d)
  | none => C.fekete j
  | some k => C.ordinary (C.code.row k)

lemma defined (i) : (C.twist i).Defined (C.L i) (C.point i) :=
  (C.fine i).defined

lemma ordinary_over (r : Row u) :
    (C.ordinary r).T.Defined (C.L (.inl r.i)) (C.ordinary r).hor := by
  intro g hg
  simp only [ordinary, Twist.scale_act, C.defined _ g hg]

/-- For a given job, horizontal points of **all** terms are individually
defined over fields from the list of just d+1 requests. -/
lemma over_terms (j : Job u) (k) :
    ∃ i, (C.terms j k).T.Defined (C.L (j.restrict i)) (C.terms j k).hor := by
  cases k with
  | none => exact ⟨none, C.defined (.inr j)⟩
  | some k => exact ⟨some _, C.ordinary_over (C.code.row k)⟩

lemma killed_terms (j : Job u) (k) : (C.terms j k).T.Killed C.period := by
  cases k with
  | none => exact C.killed.scale _
  | some _ => exact (C.killed.scale _).scale _

lemma hor (h : C.Holds K) (j : Job u) (k) :
    (C.terms j k).T.Defined K (C.terms j k).hor := by
  obtain ⟨_, hd⟩ := C.over_terms j k
  exact hd.mono (h _)

lemma ver (h : C.Holds K) (j : Job u) (k) :
    (C.terms j k).T.Defined K (C.terms j k).ver := by
  cases k with
  | none =>
    intro g hg
    simp only [terms, fekete, twist, Twist.act_apply, ← GAction.actHom_apply,
      map_sum, map_zsmul, Twist.scale_coc, scale, Sum.elim_inr, Job.weight,
      Finset.sum_smul, mul_smul, ← Finset.sum_add_distrib, ← smul_add]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have he := C.defined (.inl i) g (hg.mono (h _))
    rwa [twist, Twist.act_apply, Twist.scale_coc] at he
  | some k =>
    exact (C.hor h j (some k)).add_auto (h.fix _)

/-- Finite roster for the subsequent pole choice. -/
def Z : Set X :=
  Set.range (mark m) ∪ ⋃ (j : Job u) (k : u.Index), Set.range (C.terms j k).arg

lemma full (x : X) (hx : u.D • x = 0) : x ∈ C.Z := by
  obtain ⟨t, ht⟩ := m.surjective ⟨_, hx⟩
  exact .inl ⟨t, congrArg Subtype.val ht⟩

lemma mem [NumberField K] (j : Job u) (k) (σ : Gal(K/ℚ)) :
    (C.terms j k).z σ ∈ C.Z := by
  unfold Term.z
  split
  · exact .inr (Set.mem_iUnion₂.mpr ⟨j, k, _, rfl⟩)
  · exact C.full _ (smul_zero _)

lemma rat [IsGalois ℚ K] (h : C.Holds K) :
    ∀ z ∈ C.Z, X.Rat K z := by
  rintro z (⟨t, rfl⟩|hz)
  · exact h.grid t
  · obtain ⟨j, k, g, rfl⟩ := Set.mem_iUnion₂.mp hz
    exact (X.auto_defined_of_le d h.le).mp
      ((C.terms j k).arg_defined (C.hor h j k) (C.ver h j k) g)

lemma finite : C.Z.Finite := by
  refine (Set.finite_range _).union
    (Set.finite_iUnion (fun j => Set.finite_iUnion (fun k => ?_)))
  obtain ⟨_, hd⟩ := C.over_terms j k
  apply ((hd.smooth.finite_orbit F).image ((C.terms j k).ver - ·)).subset
  rintro _ ⟨g, rfl⟩
  exact ⟨_, ⟨g⁻¹, (g⁻¹).property, rfl⟩, rfl⟩

section Heights

variable (facts : Facts X)
include facts

private lemma bits (i : Fin u.d) (c : ℤ) (hc : |c| ≤ u.W) :
    X.height (c • C.point (.inl i)) ≤ 1 / u.D := by
  (set_option backward.isDefEq.respectTransparency false in
   have q1 := @Approx.Fine.algebraic _ _ d _ _ _ _ _ (@nf _ _ u d S p m C (Sum.inl i)) _ (@fine _ _ u d S p m C (Sum.inl i))
   let q2 : ℝ := Nat.cast (ParamV.D u)
   have q3 := @congrArg _ Prop _ _ (fun _a => _a ≤ 1 / q2) (Facts.zsmul facts c q1)
   have q4 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   have q5 := @IsStrictOrderedRing.toIsOrderedRing _ _ _ Real.instIsStrictOrderedRing
   have q6 := @AddGroup.existsAddOfLE ℝ Real.instRing.toAddGroupWithOne.toAddGroup instDistribLatticeOfLinearOrder.toSemilatticeInf.toLE
   have q7 := @Even.pow_nonneg _ _ _ q5 q6 _ (@even_two_mul ℕ Nat.instSemiring 1) (Int.cast c)
   have q8 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q4 (@bound _ _ u d S p m C (Sum.inl i)) q7
   have q9 := @congrArg _ Prop _ _ (fun _a => Int.cast c ^ 2 * _a ≤ 1 / q2) (@targetHeight.eq_1 u i)
   let q12 := ParamV.P u ^ 60001
   let q13 := Real.log q12
   let q14 := Real.log (Int.cast c)
   have q17 := OAI.NumberTheory.HeckeWeil.Money.Bridge.left (Int.cast c)
   have q18 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q12
   have q23 := fun (q11 : q13 < q14) (q15 : @LT.lt ℝ _ (Int.cast c) 0) => have q21 := (fun (q16 : -Int.cast c ≤ q12) => have q19 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q17 _ _ _ q18 q15 q16 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q19 q11 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q21 :)
   let q25 := Real.log q2
   let q27 := Real.log q2⁻¹
   let q28 := q2 ^ 2
   let q29 := q28⁻¹
   let q30 := ParamV.P u ^ 2
   let q31 : ℝ := Int.cast c ^ 2
   let q32 := q30 * q31
   let q33 := q29 * q32
   let q34 := Real.log q33
   let q36 := Real.log (ParamV.P u ^ 200000000)
   let q38 := Real.log q32
   let q39 := Real.log q30
   let q40 := Real.log q31
   let q42 := Real.log q29
   let q45 := Real.log (ParamV.P u)
   let q50 := Real.log q28
   have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000 50000000 q25
   let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q50
   let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q42
   let q57 := q55 + q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q54
   let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 6000200000000 q45
   let q60 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q27
   let q61 := q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 49969999 (Real.log 1) + q60)
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q58
   let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q39
   let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q40
   let q65 := q64 + OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q14
   let q66 := q63 + q65
   let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q38
   let q68 := q67 + OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q34
   let q69 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q13
   let q70 := q68 + (OAI.NumberTheory.HeckeWeil.Money.scale 30001 q36 + q69)
   let q71 := q66 + q70
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q62
   have q73 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q72
   have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50000000 50000000 q27
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 49969999 (Real.log 1)) _ q74
   have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q75
   let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 150000000 q25 + q57
   have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q77 _ q76
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q78
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50000000 100000000 q25
   have q82 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q81
   let q83 := OAI.NumberTheory.HeckeWeil.Money.scale 49969999 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q27
   let q84 := q59 + q83
   have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ q82
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q85
   let q87 := OAI.NumberTheory.HeckeWeil.Money.scale 50000000 q25
   let q88 := q87 + q57
   have q89 := OAI.NumberTheory.HeckeWeil.Money.payScale 50000000 2 (q84 + q88 + q71) (q84 + q77 + q71) q25 q86
   have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50000000 50000000 q50
   have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q90
   have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q91
   have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ q92
   have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q93
   have q96 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q42
   have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q50) _ q96
   have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q97
   have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ q98
   have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q99
   have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q42) _ q90
   have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q101
   have q103 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q84 _ q102
   have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q103
   have q105 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q104
   let q110 := q87 + (q55 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q42)
   let q111 := q84 + q110
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q66 q70 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q63 q65 q39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q39)))
   let q113 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q39
   let q114 := q113 + q65 + q70
   have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q114 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100000000 q84 _ q110 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100000000 q59 _ q83 q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6000200000000 100000000 q45)))
   let q116 := OAI.NumberTheory.HeckeWeil.Money.scale 6000300000000 q45 + q83 + q110
   have q117 := OAI.NumberTheory.HeckeWeil.Money.payScale 50000000 2 (q111 + q114) (q116 + q114) q45 q115
   have q120 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 50000000 _ q65 q113 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q64 _ q40
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q40)))
   have q121 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q120
   have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000 100000000 q14
   let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q40
   have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q123 _ q122
   have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q113 _ q124
   have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q70 _ q125
   have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q116 _ q126
   let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q14
   let q129 := q113 + (q123 + q128)
   let q130 := q129 + q70
   let q131 := q116 + q130
   have q132 := OAI.NumberTheory.HeckeWeil.Money.payScale 50000000 2 (q116 + (q113 + (q123 + OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q14) + q70)) q131 q14 q127
   have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6000200000000 _ _ q110 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6000200000000 _ _ q83 q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000 6000200000000 q45)))
   let q137 := OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q45 + q83 + q110
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payScale 30001 200000000 (q137 + q130) q131 q45 q136
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 30001 30001 q36
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q69 _ q139
   have q141 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q140
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q141
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q137 _ q142
   have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100000000 q13
   let q146 := OAI.NumberTheory.HeckeWeil.Money.scale 60002 q36
   have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q146 _ q145
   have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q147
   have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q148
   have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q137 _ q149
   let q151 := q146 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
   let q152 := q68 + q151
   let q153 := q129 + q152
   have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6000100000000 _ q84 q110 q45 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6000100000000 _ q59 q83 q45
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100000000 6000100000000 q45)))
   have q155 := OAI.NumberTheory.HeckeWeil.Money.payScale 100000000 60001 (q137 + q153) (q111 + q153) q45 q154
   have q161 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 49969999 q83 _ q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 49969999 _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 49969999 49969999 _)))
   have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q153 _ q161
   have q164 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q68 q151 q34 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50000000 _ _ q67 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q34)))
   let q165 := q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 99939998 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q27)
   have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q165 + q110) _ q164
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ q96
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q87 _ q167
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q165 _ q168
   let q170 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
   let q171 := q67 + q170 + q151
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q129 + q171) _ q169
   have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50000000 50000000 q38
   have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q170 _ q173
   have q175 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q174
   have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q175
   let q177 := q165 + q88
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q176
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q172 q178
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 q129 _ q171 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 q113 q63 _ q39
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q39)))
   have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q40
   have q183 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q128 _ q182
   have q184 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q183
   have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ q184
   have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q177 _ q185
   have q187 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q181 q186
   let q191 := q63 + (q64 + q128)
   have q192 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q191 + q171) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q165 q88 q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50000000 _ _ q59 q27
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 50000000 q60 _ _ q27 q74)))
   have q193 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 50000000 _ q68 q151 q34 (@OAI.NumberTheory.HeckeWeil.Money.payRight 50000000 q170 _ q67 q34
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 50000000 q34)))
   let q194 := q59 + (OAI.NumberTheory.HeckeWeil.Money.scale 99939998 (Real.log 1) + q60) + q88
   have q195 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q193
   have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q64 _ q122
   have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q197
   have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q152 _ q198
   have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q194 _ q199
   have q203 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 49969999 49969999 (Real.log 1)
   have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ q204
   have q206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q88 _ q205
   let q207 := q66 + (q68 + (q146 + q69))
   have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q206
   have q209 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 50000000 49969999 q25
   have q210 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q209
   have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q210
   have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q207 _ q211
   have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 99969999 30001 q25
   have q215 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q214
   have q216 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q61 _ q215
   have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ q216
   have q225 := fun (q24 : Real.log 1 ≤ q25) (q26 : q27 < q34) (q35 : q36 ≤ q25) (q37 : q38 = q39 + q40) (q41 : q34 = q42 + q38) (q43 : Real.log 1 = 0) (q44 : q13 = OAI.NumberTheory.HeckeWeil.Money.scale 60001 q45)
     (q46 : q36 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q45) (q47 : q40 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q14) (q48 : q39 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q45) (q49 : q42 = -q50)
     (q51 : q50 = OAI.NumberTheory.HeckeWeil.Money.scale 2 q25) (q52 : q27 = -q25) => have q80 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q79 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q52) :);
     have q95 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q89 q94 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q51) :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q49 :);
     have q107 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q100 q105 q106 :); have q108 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q95 q107 :); have q109 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q80 q108 :);
     have q118 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q48 :); have q119 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q112 q117 q118 :); have q133 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q47 :);
     have q134 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q132 q133 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q119 q134 :); have q144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q138 q143
     (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q46) :); have q156 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q44 :); have q157 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q150 q155 q156 :);
     have q158 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q144 q157 :); have q159 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q135 q158 :); have q160 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q109 q159 :);
     have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 49969999 _) q162 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q43) :);
     have q180 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q166 q179 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q34 _ q41) :); have q188 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q178 q187
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q38 _ q37) :); have q189 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q180 q188 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q163 q189 :);
     have q196 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q192 q195 q26 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q212 q24 :); have q218 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 30001 q71 q207 _ q36 (@OAI.NumberTheory.HeckeWeil.Money.payRight 30001 q70 _ q66 q36 q141)) q217 q35 :); have q219 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q213 q218 :);
     have q223 := (fun (q53 : q14 ≤ q13) => have q201 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q200 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100000000 _ _ q194 q13
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 100000000 q152 _ q66 q13 q148)) q53 :); have q202 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q196 q201 :); have q220 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q202 q219 :);
     have q221 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q190 q220 :); have q222 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q160 q221 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q222 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q223 :)
   have q226 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q234 := fun (q227 : 0 < q28) (q228 : 0 ≤ q2) => have q232 := (fun (q229 : q2 ≤ 0) => have q230 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q228 q229 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q230 q227 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q232 :)
   have q241 := fun (q235 : 0 < q29) => have q239 := (fun (q236 : q28 ≤ 0) => have q237 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q28) q236 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q237 q235 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q239 :)
   have q249 := fun (q242 : 0 < q33) (q243 : 0 ≤ q32) => have q247 := (fun (q244 : q29 ≤ 0) => have q245 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q244 q243 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q245 q242 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q247 :)
   have q250 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2)
   have q251 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q250
   have q252 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (Int.cast c) 2
   have q253 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Int.cast c)
   have q254 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
   have q255 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q253 q254
   have q256 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (Int.cast c) 1
   have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q255 q256
   have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q252 q257
   have q259 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv (ParamV.P u ^ 2) (q2 ^ 2)
   have q260 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 2
   have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q261 q254
   have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 1
   have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q262 q263
   have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q260 q264
   have q266 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN q2 2
   have q267 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q254
   have q268 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q2 1
   have q269 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q267 q268
   have q270 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q266 q269
   have q271 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q270
   have q272 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q265 q271
   have q273 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q30 q29
   have q274 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q272 q273
   have q275 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q259 q274
   have q276 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q258 q275
   have q277 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q276 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q31 _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q29 q30 q31))
   have q278 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 q2
   have q279 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (q2⁻¹)
   have q280 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q278 q279
   have q281 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q277 q280
   have q285 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 1
   have q286 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Int.cast c) 1
   have q287 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q285 q286
   have q302 := fun (q295 : 0 < q30) (q296 : 0 ≤ ParamV.P u) => have q300 := (fun (q297 : ParamV.P u ≤ 0) => have q298 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q296 q297 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q298 q295 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q300 :)
   have q310 := fun (q303 : 0 < q32) (q304 : 0 ≤ q31) => have q308 := (fun (q305 : q30 ≤ 0) => have q306 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q305 q304 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q306 q303 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q308 :)
   have q318 := fun (q311 : 0 < q33) (q312 : 0 ≤ q29) => have q316 := (fun (q313 : q32 ≤ 0) => have q314 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q312 q313 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q314 q311 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q316 :)
   have q319 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q28) (OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q2 1)
   have q324 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 30000
   have q329 := fun (q322 : 0 ≤ q12) => have q327 := (fun (q323 : ParamV.P u < 0) => have q325 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.neg q324 q323 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q325 q322 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q327 :)
   let q330 : ℝ := Nat.cast (ParamV.W u)
   have q331 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q330
   have q332 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q331
   have q333 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 60001
   have q334 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 60000
   have q335 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q261 q334
   have q336 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 60000
   have q337 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q335 q336
   have q338 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q333 q337
   have q339 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q331 q338
   have q340 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q339 (ParamV.W_real u)
   have q341 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q340
   have q342 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q332 q341
   have q343 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q329 q342
   have q346 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q261 q347
   have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q348 q349
   have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q346 q350
   have q352 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q351
   have q353 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q352 (ParamV.D_real u)
   have q357 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 60001
   have q358 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q359 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (Int.cast c) 2
   have q360 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 2
   have q369 := fun (q362 : 0 < q31) (q363 : @LE.le ℝ _ (Int.cast c) 0) => have q367 := (fun (q364 : @LE.le ℝ _ 0 (Int.cast c)) => have q365 := (OAI.NumberTheory.HeckeWeil.Money.DB.powZero _ 1 q364 q363 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q365 q362 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q367 :)
   have q377 := fun (q370 : 0 < q32) (q371 : 0 ≤ q30) => have q375 := (fun (q372 : q31 ≤ 0) => have q373 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q371 q372 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q373 q370 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q375 :)
   have q385 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Int.cast c)
   have q390 := fun (q382 : q13 < q14) (q383 : @LT.lt ℝ _ 0 (Int.cast c)) => have q388 := (fun (q384 : Int.cast c ≤ q12) => have q386 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q385 _ _ _ q18 q383 q384 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q386 q382 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q388 :)
   have q395 := fun (q379 : q13 < q14) (q380 : Int.cast c ≤ q12) => have q393 := (fun (q381 : @LT.lt ℝ _ 0 (Int.cast c)) => have q391 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q390 q379 q381 :);
     (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q391 q380 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q393 :)
   let q398 : ℝ := |Int.cast c|
   have q402 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q330
   have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q12) _ q402
   let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q398
   have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Int.cast c) + q404) _ q403
   have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q330) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
   have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (Int.cast c) + q404) _ q406
   have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (Int.cast c)
   have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q404 _ q409
   let q411 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q330 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
   have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q411 _ q410
   have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q398
   have q414 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Int.cast c)) _ q413
   have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q411 _ q414
   have q422 := fun (q396 : q330 = q12) (q397 : Int.cast c ≤ q398) (q399 : q398 ≤ q330) => have q401 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q396 :);
     have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q405 q407 q401 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q412 q415 q397 :);
     have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q408 q416 :); have q420 := (fun (q400 : q12 < Int.cast c) => have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q12 _
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q411 _ q12 q406) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q409)) q400)
     (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q398 q330 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q398 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q404 _ _ q398 q413)) q405 q399) :);
     have q419 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q417 q418 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q419 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q420 :)
   have q423 := OAI.NumberTheory.HeckeWeil.Money.DB.absA (Int.cast c)
   have q424 := OAI.NumberTheory.HeckeWeil.Money.Translate.zabs c
   have q425 := OAI.NumberTheory.HeckeWeil.Money.Translate.znat (ParamV.W u)
   have q426 := OAI.NumberTheory.HeckeWeil.Money.Translate.z_le _ _ _ _ q424 q425
   have q427 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q426 hc
   have q428 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q422 q340 q423 q427
   have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Int.cast c)
   have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q404 _ q436
   have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q411 _ q437
   have q439 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q438
   have q442 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (Int.cast c) + OAI.NumberTheory.HeckeWeil.Money.scale 2 q398) _ q406
   have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q398) _ q436
   have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q330 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q12) _ q443
   have q445 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q444
   have q451 := fun (q432 : q330 = q12) (q433 : -Int.cast c ≤ q398) (q434 : q398 ≤ q330) => have q440 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q439 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q411 q398
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q404 _ _ q398 q413)) q433 :); have q441 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q330 q12 q405 q407
     (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q330 q12 q432)) q440 :); have q449 := (fun (q435 : q12 < -Int.cast c) => have q446 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q442 q445 q435 :);
     have q447 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q446 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q398 q330 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q398
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q404 _ _ q398 q413)) q405 q434) :); have q448 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q441 q447 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q448 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q449 :)
   have q452 := OAI.NumberTheory.HeckeWeil.Money.DB.absB (Int.cast c)
   have q453 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q451 q340 q452 q427
   have q455 := fun (q10 : ¬Int.cast c ^ 2 * (ParamV.P u ^ 2 / q2 ^ 2) ≤ 1 / q2) => have q282 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q281 q10 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q282 :);
     have q284 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q251 q283 :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q249 q284 q287 :); have q289 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q241 q288 :);
     have q290 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q234 q289 q250 :); have q291 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q226 q290 :); have q292 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) OAI.NumberTheory.HeckeWeil.Money.DB.onePos q291 :); have q293 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos
     (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q2) q290 :); have q294 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q293 q283 :); have q320 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q318 q284 q319 :);
     have q321 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q310 q320 q286 :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q302 q321 q343 :);
     have q345 := (OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q344 :); have q354 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q345 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q353) :);
     have q355 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q320 :); have q356 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q284 :);
     have q361 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q225 q292 q294 q354 q355 q356 Real.log_one q357 q358 q359 q360 (Real.log_inv q28) (OAI.NumberTheory.HeckeWeil.Money.DB.powLog q2 2) (Real.log_inv q2) :);
     have q378 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q377 q320 q285 :); have q429 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q395 q361 q428 :);
     have q430 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q369 q378 q429 :); have q431 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q23 q361 q430 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q431 q453 :)
   have q456 := le_imp_le_of_le_of_le q8 (@le_refl ℝ Real.instPreorder (1 / q2)) (Eq.mpr (id q9) (Classical.byContradiction q455))
   exact Eq.mpr (id q3) q456)

variable [NumberField F]

omit facts in
private lemma scaled_alg (i : Fin u.d) (c : ℤ) :
    X.Rat alg (c • C.point (.inl i)) := by
  rw [← X.auto_smooth_iff d]
  exact ((X.auto_smooth_iff d).mpr (C.fine _).algebraic).zsmul _

private lemma vertical (j : Job u) : X.height (C.fekete j).ver ≤ 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := fun (q1 : Fin (ParamV.d u)) => @scaled_alg _ _ d S u p m C qi1 q1 (j.edge q1)
   have q3 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
   have q4 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
   have q7 := @Nat.cast_one ℤ Int.instRing.toAddGroupWithOne.toAddMonoidWithOne
   have q8 := congrFun' (@congrArg _ (ℤ → Prop) _ _ LE.le (Eq.symm q7)) (Nat.cast (ParamV.W u))
   have q9 := @Nat.cast_le _ _ _ Int.instAddLeftMono Int.instZeroLEOneClass Int.instCharZero 1 (ParamV.W u)
   have q10 := cast (Eq.symm (Eq.trans q8 (propext q9))) (ParamV.W_pos u)
   have q12 := fun (q5 : Fin (ParamV.d u)) (q6 : q5 ∈ Finset.univ) => @bits _ _ d S _ p m C facts q5 _ (LE.le.trans (And.left (@Job.valid u j) q5) q10)
   have q13 := @Nat.cast_nonneg' _ _ _ q4 Real.instZeroLEOneClass (ParamV.d u)
   have q14 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q3 (@Finset.sum_le_sum _ _ _ _ _ _ _ q4 q12) q13
   let q15 : ℝ := Nat.cast (ParamV.D u)
   let q16 := 1 / q15
   have q17 := @Finset.sum_const (Fin (ParamV.d u)) ℝ Finset.univ Real.instAddCommMonoid q16
   let q18 : ℝ := Nat.cast (ParamV.d u)
   have q19 := @congrArg _ Prop _ _ (fun _a => q18 * _a ≤ 1) q17
   have q20 := @Finset.card_univ (Fin (ParamV.d u)) (Fin.fintype (ParamV.d u))
   have q21 := @congrArg _ Prop _ _ (fun _a => q18 * _a • q16 ≤ 1) q20
   have q22 := @congrArg _ Prop _ _ (fun _a => q18 * _a • q16 ≤ 1) (Fintype.card_fin (ParamV.d u))
   have q23 := @nsmul_eq_mul ℝ Real.semiring.toNonAssocSemiring (ParamV.d u) q16
   have q24 := @congrArg _ Prop _ _ (fun _a => q18 * _a ≤ 1) q23
   let q26 := q15⁻¹
   let q27 := Real.log q26
   let q28 := Real.log q15
   have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27)
   let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 200000000 (Real.log (ParamV.P u))
   let q31 := q30 + OAI.NumberTheory.HeckeWeil.Money.scale 1999999 (Real.log 1)
   have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q29
   let q33 := q18 * q18
   let q34 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log q33)
   let q35 := Real.log q18
   let q36 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 2000000 q35
   let q37 := q26 * q33
   let q38 := Real.log q37
   let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q38
   let q40 := Real.log (ParamV.P u ^ 100)
   let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 2000000 q40
   let q42 := Real.log (ParamV.P u ^ 200000000)
   let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q42
   let q44 := q36 + (q39 + (q41 + q43))
   have q45 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q32
   have q46 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q27) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q28)
   have q47 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q46
   have q48 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q47
   have q49 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q48
   have q50 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q15)
   have q51 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q45 q49 q50
   have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2000000 q40
   have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q52
   have q54 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q53
   have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q54
   let q56 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q27 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
   let q57 := q31 + q56
   have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q55
   let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q40
   let q60 := q36 + (q39 + (q59 + q43))
   have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 q31 _ q56 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200000000 q30 _ _ _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200000000 200000000 _)))
   have q62 := OAI.NumberTheory.HeckeWeil.Money.payScale 2000000 100 (q57 + q60) (OAI.NumberTheory.HeckeWeil.Money.scale 400000000 (Real.log (ParamV.P u)) + OAI.NumberTheory.HeckeWeil.Money.scale 1999999 (Real.log 1) + q56 + q60) (Real.log
     (ParamV.P u)) q61
   have q63 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100
   have q64 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q63
   have q65 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q58 q62 q64
   have q66 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q51 q65
   have q67 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42)
   have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q67
   have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q68
   have q70 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q69
   have q71 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
   have q72 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 200000000 _ _ _ q61) q70 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q71)
   let q73 := q59 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q42
   let q74 := q39 + q73
   have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q36 + q74) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1999999 q31 _ q56 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1999999 _ _ q30 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1999999 1999999 _)))
   have q76 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
   have q77 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 1999999 _) q75 q76
   let q78 := q30 + OAI.NumberTheory.HeckeWeil.Money.scale 3999998 (Real.log 1)
   have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q78 + q56) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q74 q36 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q39 q73 q38
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)))
   have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Real.log q33)
   have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2000000 q35) _ q80
   let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q38 + q73
   have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q81
   let q84 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q27 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
   let q85 := q78 + q84
   have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q83
   have q87 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q56 _ q78 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q27
     (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27)))) q86
   have q88 := OAI.NumberTheory.HeckeWeil.Money.relax _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos
   have q89 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q18
   have q90 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 q15
   have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q26
   have q92 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q90 q91
   have q93 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q89 q92
   have q94 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q18 q26
   have q95 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q93 q94
   have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q89 q95
   have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q96 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q18 _)
     (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass q26 q18 q18))
   have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q97 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1)
   have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q36 _ q82 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q34 q35
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2000000 1 q35)))
   have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2000001 1 q35
   have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q109
   have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q82 _ q110
   have q112 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q85 _ q111
   have q113 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q108 q112
   have q121 := fun (q114 : 0 < q37) (q115 : 0 ≤ q26) => have q119 := (fun (q116 : q33 ≤ 0) => have q117 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q115 q116 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q117 q114 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q119 :)
   have q122 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q15
   have q123 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q122
   have q124 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q15) q123
   let q129 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 2000002 q35
   have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q129 + q82) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q78 q84 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q30 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3999997 1 _)))
   have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q39 q73 q38 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38))
   let q132 := q30 + OAI.NumberTheory.HeckeWeil.Money.scale 3999997 (Real.log 1) + q84
   have q133 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q129 + q82) (q129 + q74) q132 q38 q131
   have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2000000 q35
   have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q137
   have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q138
   have q140 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q139
   let q141 := q34 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q35
   have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2000000 q73 _ q39 q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2000000 q59 q41 _ q40 q52))
   have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q142
   have q151 := fun (q144 : 0 < q33) (q145 : 0 ≤ q18) => have q149 := (fun (q146 : q18 ≤ 0) => have q147 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulNB _ _ q145 q146 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q147 q144 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q149 :)
   have q152 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q89
   have q154 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100
   have q155 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
   have q156 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99
   have q157 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q155 q156
   have q158 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99
   have q159 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q157 q158
   have q160 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q154 q159
   have q161 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q89 q160
   have q162 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q161 (ParamV.d_real u)
   have q163 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q162
   let q166 := q39 + (q41 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q42)
   have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q141 + q166) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1999998 q31 _ q84 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1999998 _ _ q30 _
     (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1999999 1999998 _)))
   have q168 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1999998 q35
   have q169 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q34 _ q168
   have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q166 _ q169
   let q171 := q31 + q84
   have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight 1999998 (q141 + q166) (q36 + q166) q171 q35 q170
   have q173 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
   have q174 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ q89
   have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q41 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q42)
   have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q39 _ q178
   have q180 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q179
   have q181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q171 _ q180
   have q188 := fun (q182 : 0 < q26) => have q186 := (fun (q183 : q15 ≤ 0) => have q184 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q15) q183 :);
     (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q184 q182 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q186 :)
   have q196 := fun (q189 : 0 < q37) (q190 : 0 ≤ q33) => have q194 := (fun (q191 : q26 ≤ 0) => have q192 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulBN _ _ q191 q190 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q192 q189 :) :);
     (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q194 :)
   have q199 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
   have q200 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
   have q201 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q155 q200
   have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
   have q203 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q201 q202
   have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q199 q203
   have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q122 q204
   have q206 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q205 (ParamV.D_real u)
   have q207 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q206
   have q215 := fun (q25 : ¬q18 * (Nat.cast (ParamV.d u) * q16) ≤ 1) => have q99 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q98 q25 :); have q100 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q99 :);
     have q101 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q88 q100 :); have q102 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q101 :); have q103 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q102 :);
     have q104 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q79 q87 q103 :); have q105 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q77 q104 :); have q106 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q72 q105 :);
     have q107 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q66 q106 :); have q125 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q121 q101 q124 :); have q126 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q125 :);
     have q127 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q126 :); have q128 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q113 q127 :);
     have q134 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q100 :); have q135 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q130 q133 q134 :);
     have q136 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q128 q135 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q151 q125 q152 :); have q164 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q153 q163 :);
     have q165 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q140 q143 q164 :); have q175 := (OAI.NumberTheory.HeckeWeil.Money.Translate.unitP _ q174 q153 :); have q176 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
     (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ _ _ q173 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q175 :); have q177 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q167 q172 q176 :);
     have q197 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q196 q101 (OAI.NumberTheory.HeckeWeil.Money.DB.square q18) :); have q198 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q188 q197 :);
     have q208 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q198 q207 :); have q209 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q208 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q206) :);
     have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q181 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q171 _ q44 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q84 _ q31 q28
     (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q28 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q28)))) q209 :); have q211 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q177 q210 :);
     have q212 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q165 q211 :); have q213 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q136 q212 :); have q214 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q107 q213 :);
     (OAI.NumberTheory.HeckeWeil.Money.crash _ q214 :)
   have q216 := Eq.mpr (id q22) (Eq.mpr (id q24) (Classical.byContradiction q215))
   have q217 := LE.le.trans q14 (Eq.mpr (id q19) (Eq.mpr (id q21) q216))
   exact @id (AV.height X (fekete C j).ver ≤ 1) (LE.le.trans (Facts.sum facts q2) q217))

private lemma arg_height (t : Term (X.auto d)) {n} (hn : 0 < n) (k : t.T.Killed n)
    (h : t.T.Smooth t.hor) (v : t.T.Smooth t.ver) (g) :
    X.height (t.arg g) ≤ 2 * (X.height t.ver + X.height t.hor) := by
  have rat {x} (hx : t.T.Smooth x) : X.Rat alg x :=
    (X.auto_smooth_iff d).mp (t.T.smooth_iff.mp hx)
  refine (facts.sub (rat v) (rat (h.act g⁻¹))).trans ?_
  rw [Twist.act_apply, add_comm (t.T.coc _), facts.tors n
    ((X.auto_smooth_iff d).mp ((t.T.smooth_iff.mp h).act _))
    ((X.auto_smooth_iff d).mp (t.T.coc_smooth _)) hn (k _),
    X.auto_act, facts.act (d (g⁻¹).property) (rat h)]

set_option maxHeartbeats 4000000 in
lemma height [NumberField K] (h : C.Holds K) (j : Job u) (k) (σ : Gal(K/ℚ)) :
    X.height ((C.terms j k).z σ) ≤ u.allowance k := by
  unfold Term.z
  split
  · have hp : 0 < C.period := p.property.pos.trans_le C.timing.ple
    refine (arg_height facts _ hp (C.killed_terms j k)
      (C.hor h j k).smooth (C.ver h j k).smooth _).trans ?_
    cases k with
    | none =>
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 _ _
       have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q2 := @congrArg _ Prop _ _ (fun _a => 2 * (AV.height X _a.ver + AV.height X _a.hor) ≤ ParamV.allowance u none) (@terms.eq_1 _ _ d S u p m C j)
       have q3 := @congrArg _ Prop _ _ (fun _a => 2 * (AV.height X (fekete C j).ver + AV.height X (fekete C j).hor) ≤ _a) (ParamV.allowance.eq_1 u)
       have q4 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
       have q5 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
       have q6 := @le_refl ℝ Real.instPreorder (AV.height X (fekete C j).hor)
       have q7 := @add_le_add _ _ _ q5 (@covariant_swap_add_of_covariant_add _ _ _ q5) _ _ _ _ (@vertical _ _ d S u p m C facts qi1 j) q6
       have q8 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q4 q7 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
       let q9 := ParamV.X u ^ 22
       have q10 := @congrArg _ Prop _ _ (fun _a => 2 * (1 + _a) ≤ q9) (@targetHeight.eq_2 u j)
       let q12 : ℝ := Nat.cast (Param.r u.base)
       let q13 := Real.log q12
       have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 93577650903258077452428017043736258150399999999999999999999999999999999999999999999999999999999999166073406210525316974942483313039961866895360 q13
       let q15 := Real.log (q12 ^ 22)
       let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15
       have q17 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q14
       let q18 : ℝ := Nat.cast u.base.t
       let q19 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q18
       let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19
       let q21 := q20 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)
       have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _ q17
       have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q22
       let q24 := q12 ^ 20
       let q25 := Real.log q24
       let q26 := 1 + q24
       let q27 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q26)
       let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q27
       let q29 := Real.log q26
       let q30 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q18)
       let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30
       let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29 + q31
       let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25 + q28 + q32
       let q34 := Real.log q19
       let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q34
       let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q35
       let q37 := Real.log q18
       let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q37
       let q39 := q38 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q40 := q36 + q39
       let q41 := q33 + q40
       have q42 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q23
       let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
       let q44 := q16 + OAI.NumberTheory.HeckeWeil.Money.scale 93577650903258077452428017043736258150399999999999999999999999999999999999999999999999999999999999166073406210525316974942483313039961866895360 q13
       let q45 := q21 + q44
       let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q45
       have q47 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 22
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q21 + (q16 + q43)) + q41) (q46 + q41) q13 q42
       have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q21 q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q16 _ q43 q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15)))
       have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q48
       have q50 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q12 22
       have q51 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q47 q49 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q50)
       have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q40 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q32 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q28 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25)))
       let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q15
       let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q21 + (q53 + q43))
       have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q52
       have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 _ _ q21 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 q43 _ q53 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 q13)))
       let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q25
       let q58 := q57 + q28
       let q59 := q58 + q32
       let q60 := q59 + q40
       have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ q56
       let q62 := q53 + OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 q13
       let q63 := q21 + q62
       let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q63 + q60
       have q65 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 20 (q54 + q60) q64 q13 q61
       have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q12 20
       have q67 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q66
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q55 q65 q67
       have q69 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q51 q68
       have q70 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
       have q71 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q70
       have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q71
       have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ q72
       let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q63
       let q75 := q74 + q60
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q75 q64 1 q73
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q78
       have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q79
       have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ q80
       have q82 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q75
         (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q63 + q60) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q81
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q82 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
         (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
       have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q39 _ q36 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q84
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q81 q85 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
       have q87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q83 q86
       have q88 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q69 q87
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q21 _ q62 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q20 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       let q90 := q36 + (q38 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q59 + q90) _ q89
       have q92 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
       have q93 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q91 q92
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q58 q32 q27
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q28 q57 q27
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q27)))
       let q95 := q20 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
       let q96 := q95 + q62
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96) _ q94
       have q98 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q98
       have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q99
       have q101 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q96 _ q100
       let q102 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q27
       let q103 := q57 + q102
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q103 + q32 + q90) _ q101
       have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q32 _ q103 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q31 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29)))
       have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q96) _ q105
       have q107 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 q106
       have q108 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q12 11
       have q109 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q110 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 20
       have q111 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q12 (Nat.cast (OfNat.ofNat (nat_lit 20)))) _ q110 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q24
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 19))
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q12 19))
       have q112 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q111
       have q113 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q109 q112
       have q114 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 22
       have q115 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q12 (Nat.cast (OfNat.ofNat (nat_lit 22)))) _ q114 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 21))
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q12 21))
       have q116 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q113 q115
       have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q95 q62 q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ q20 _ q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q19)))
       let q125 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29
       let q126 := q125 + q31
       let q127 := q103 + q126
       have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q127 + q90) _ q124
       have q129 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q126 _ q103 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31 _ q125 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30)))
       let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
       let q131 := q130 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1)
       let q132 := q131 + q62
       let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q132
       have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q129
       have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q18 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q137 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q135 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q136)
       have q138 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q128 q134 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q137)
       have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _ q139
       let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q37 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q142 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q141 _ q140
       let q143 := q103 + (q125 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q30)
       have q144 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q142
       have q145 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q144
       have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q37
       have q147 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q146
       have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q36 _ q147
       have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q148
       have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q149
       have q151 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q145 q150
       have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q34
       have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q152
       have q154 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q141 _ q153
       have q155 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q154
       have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q155
       have q166 := fun (q157 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q158 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
         have q160 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q157 :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q158 :); have q164 := (fun (q159 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
         have q162 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q159) :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q160 q162 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q163 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q164 :)
       have q167 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q166 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q168 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
       have q169 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
       have q170 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q171 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
       have q172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q171 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
       have q173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q169 q172
       have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q173 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
       have q175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q168 q174
       have q176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q175
       have q177 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q18
       have q178 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q176 q177
       have q179 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q178 (Param.t_big u.base)
       have q180 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q179
       have q181 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q167 q180
       have q182 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q181
       have q183 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q151 q156 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q182)
       have q184 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q138 q183
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q187
       have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q188
       have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q189
       let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q34
       let q192 := q191 + q141
       let q193 := q143 + q192
       have q194 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _ q190
       let q195 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q132 + q193
       have q196 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q195 (q133 + q193) (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q194
       have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
       have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q197
       have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q198
       have q200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q193 _ q199
       let q201 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q132
       have q202 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q195 (q201 + q193) 1 q200
       have q203 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q196 q202 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q37) _ q204
       have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _ q205
       have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q143 _ q206
       have q208 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q207
       have q209 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q143 q37
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q39 q191 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q38 _ q37 q146)))
       have q210 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q209 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q18 (@Real.exp_pos _) q179)
       have q211 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q203 q210
       let q212 := q191 + q39
       have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q126 _ q103 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q31 _ q125 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q30)))
       have q214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q213
       have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q62 _ q131 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q53 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999241884914736841197249947712102763601697177600 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13)))
       let q216 := q127 + q212
       have q217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ q215
       have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q18 q136
       have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
       have q220 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
       have q221 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q220 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q18 q18 q109 q177))
       have q222 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q219 q221
       have q223 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q222 (Param.r_eq u.base)
       have q224 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q218 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q223)
       have q225 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q214 q217 q224
       have q226 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q44 _ q131 q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q16 q53 _ q15
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q15)))
       have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q216 _ q226
       have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q27
       have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q57 _ q228
       have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q229
       have q231 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q230
       have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + (q131 + q44)) _ q231
       have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 q131 _ q44 q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 q130 _ _ q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 q19)))
       let q237 := q58 + q126
       let q238 := q237 + q212
       have q239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q236
       have q240 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 _) q239 q181
       have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
       have q242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
       let q243 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (Real.log 1) + q44
       have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q243 _ q242
       have q245 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q244
       have q246 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q238 _ q34
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q212 q237 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q191 q39 q34 q153))) q245
       have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q247
       have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q248
       have q250 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q243 _ q249
       have q251 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q238 _ q250
       let q252 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q243 + q238
       have q253 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q252
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q243 + q238) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q251
       have q254 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q253
       have q255 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q246 q254
       let q256 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q243
       let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q35 + q39
       let q258 := q237 + q257
       let q259 := q34 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q260 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q256 + q258) q252 q259 q255
       have q261 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q95 q44 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q20 _ q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169716027 1733 q19)))
       have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q258 _ q261
       have q263 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q260 q262 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q19 q34 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19) 128 q181)
       have q264 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q240 q263
       have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q58 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q125 q31 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q29))
       have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q257 _ q265
       let q267 := q95 + q44
       let q268 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q267
       have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q268 _ q266
       have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q271 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q270
       have q272 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q271
       have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q267 _ q272
       let q274 := q59 + q257
       have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q273
       let q276 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q267
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q268 + q274) (q276 + q274)
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q275
       have q278 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q257 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q58 _ q32 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q57 _ q28 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25)))
       have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q276 _ q278
       have q280 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q277 q279
       have q281 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q26
       have q282 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q12 10
       have q283 := OAI.NumberTheory.HeckeWeil.Money.DB.addPN _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q282
       let q287 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q24
       let q288 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
       have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q287 + q288) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
       have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q24)
       let q291 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q24
       let q292 := q291 + q288
       have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight 2 (q287 + q288) q292 (OAI.NumberTheory.HeckeWeil.Money.scale 4 1) q24 q290
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q289 q293
       have q297 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q292 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
       have q298 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q292) (OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q292) 1 q297
       have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q291 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q26)
       have q300 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ q299
       let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q26
       have q303 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q287 + q302)) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + (q291 + q302)) q24
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q287 q291 _ q24 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q24)))
       have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q302 _ q287 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))
       have q310 := fun (q284 : q26 = q26) (q285 : OAI.NumberTheory.HeckeWeil.Money.scale 2 1 < q26) => have q295 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q284 :); have q296 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q287 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q26))) q294 q295 :);
         have q301 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q298 q300 q285 :); have q308 := (fun (q286 : q287 ≤ q26) => have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q304 q286 :);
         have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q301 q305 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q296 q306 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q307 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q308 :)
       have q311 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q26
       have q318 := fun (q312 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 < q29) (q313 : 0 < q26) => have q316 := (fun
         (q314 : q26 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 2 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q26 q29 q281 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) 1) q313 q314) q312 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q316 :)
       let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 20 q13
       have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q13
       have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log 1)) _ q336
       let q338 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q19
       have q339 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q337
       have q340 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q339
       let q341 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
       let q342 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q30
       let q343 := q125 + q342
       let q344 := q341 + q343
       let q345 := q344 + q40
       have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q345 _ q340
       let q347 := q338 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log 1) + q43)
       let q348 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q347
       let q349 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q13
       let q350 := q338 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 (Real.log 1) + q349)
       let q351 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q350
       have q352 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 20 (q348 + q345)
         (q351 + q345) q13 q346
       have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q348 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q344 _ q40 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q341 _ q343 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25)))
       let q355 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q347
       let q356 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q25
       let q357 := q356 + q343
       let q358 := q357 + q40
       let q359 := q355 + q358
       have q360 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q359 (q348 + q358) 1
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q348 _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q347 _ q71))
       have q361 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q359
         (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q347 + q358) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q355 _ q358 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q347 _ q79))
       have q363 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q355 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q40 q90 q357 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q39 _ q36 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q38 _ q204)))
       have q367 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999923598782131810133367812743015597105859264512
         (Real.log 1)
       have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q367
       have q369 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q368
       have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q369
       let q371 := q357 + q90
       have q372 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _ q370
       have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q19
       let q376 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q43
       have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q376 _ q375
       have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q377
       have q379 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q371 _ q378
       have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q90 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q343 _ q356 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q342 _ q125 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q30)))
       let q381 := q130 + q376
       let q382 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q381
       have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q382 _ q380
       let q386 := q356 + (q125 + OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211455999999999999999999999999999999999999999999999999999999999996967539658947364788999790848411054406788710400 q30)
       have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q386 _ q142
       have q388 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q382 _ q387
       have q389 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q382 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q90 q386 q37 q148)
       have q390 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 q389
       have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q382 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q192 q386 q34 q154)
       have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q394 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q393
       have q395 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q394
       have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q381 _ q395
       let q397 := q386 + q192
       have q398 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q397 _ q396
       let q399 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q381 + q397
       have q400 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q399 (q382 + q397) (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q398
       let q401 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q381
       have q402 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q399 (q401 + q397) 1
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q397 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q381 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ _ _ q197)))
       have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q212 q386 q37
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q39 q191 q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q38 _ q37 q146)))
       have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q343 _ q356 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q342 _ q125 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394355200 q30)))
       have q410 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q401 _ q409
       have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q336
       have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q411
       have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q412
       let q414 := q357 + q212
       have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q414 _ q413
       have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394353467 q19
       let q418 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q349
       have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q418 _ q417
       have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q419
       have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q414 _ q420
       have q425 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q25
       have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q343 _ q425
       have q427 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _ q426
       let q428 := OAI.NumberTheory.HeckeWeil.Money.scale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394353467 q19 + q418
       let q429 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q428
       have q430 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q429 _ q427
       have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q212 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q343 _ q341 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q125 _ q342 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29)))
       have q432 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q429 _ q431
       let q434 := q341 + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q29 + q342)
       have q435 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q434 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q191 q39 q34 q153)
       let q436 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q428
       have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q436 _ q435
       have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
       have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q428 _ q438
       let q440 := q434 + q212
       have q441 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q440 _ q439
       have q442 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q437 q441
       have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 75482795759870253719299608918944551738015744 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q444 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q443
       have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1) _ q444
       have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q428 _ q445
       have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q440 _ q446
       let q448 := q429 + q440
       have q449 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q448
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q428 + q440) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q447
       have q450 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q449
       have q451 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q442 q450
       let q452 := q434 + q257
       have q453 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q436 + q452) q448 q259 q451
       have q454 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q338 q418 q19
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394353467 1733 q19))
       have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q452 _ q454
       have q458 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q257 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q343 _ q341 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q125 _ q342 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q29)))
       let q459 := q338 + q418
       let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q459
       have q461 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q458
       have q462 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 75482795759870253719299608918944551738015744 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q463 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q462
       have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q463
       have q465 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q459 _ q464
       let q466 := q344 + q257
       have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q466 _ q465
       have q468 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 1 (q460 + q466)
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q459 + q466) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q467
       have q469 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q418 _ q338 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _ _ q349 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 _)))
       have q470 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q466 _ q469
       have q471 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q468 q470
       have q473 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 589709341873986357182028194679254310453248
         (Real.log 1)
       have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q349 _ q473
       have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q338 _ q474
       have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q475
       have q477 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q466 _ q476
       have q478 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q479 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q478
       have q480 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q479
       have q481 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q350 _ q480
       have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q466 _ q481
       have q483 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q350 + q466) (q351 + q466) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q482
       have q484 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q344 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q36 q39 _ q140)
       have q485 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q351 _ q484
       have q486 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q483 q485
       have q487 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q488 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q487 2
       have q497 := fun (q319 : q25 = q320 → Real.log 1 = 0 → q30 = q19 → OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → q30 ≤ q13 → 0 < q19 → q25 < q29 → q29 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1 → 1 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q321 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q259 ≤ q19) (q322 : q25 < q29) (q323 : q34 = Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q37) (q324 : 0 < q19)
         (q325 : q30 ≤ q13) (q326 : q30 = q19) (q327 : Real.log (Real.exp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q37)
         (q328 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1)
         (q329 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q330 : Real.log 1 = 0) (q331 : Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         (q332 : OAI.NumberTheory.HeckeWeil.Money.scale 1
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
         (q333 : q25 = q320) (q334 : @LT.lt ℝ _ 0 1) => have q354 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q352 q353 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q333) :);
         have q362 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q360 q361 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q332) :); have q364 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q355 _ q358 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q347 _ q79)) q363
         (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q331) :); have q365 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q362 q364 :); have q366 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q354 q365 :);
         have q373 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q330 :); have q374 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q372
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999923598782131810133367812743015597105859264512 _) q373 :);
         have q384 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q379 q383 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q326) :); have q385 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q374 q384 :);
         have q392 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q390 q391 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q323) :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q400 q402 q328 :);
         have q404 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q392 q403 :); have q405 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q385 q404 :); have q406 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q366 q405 :);
         have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q397 q401 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q192 q386 _ q206)) q407 q327 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q415 q325 :);
         have q422 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998483769829473682394499895424205527203394353467 _) q421 q324 :);
         have q423 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q416 q422 :); have q424 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q408 q423 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q430 q432 q322 :);
         have q456 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q453 q455 q321 :); have q457 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q433 q456 :); have q495 := (fun (q335 : q29 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) => have q472 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q461 q471 q335 :); have q489 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q488 q334 (q319 q333 q330 q326 q329 q325 q324 q322 q335) :);
         have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q477 q486 q489 :); have q491 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q472 q490 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q457 q491 :);
         have q493 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q424 q492 :); have q494 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q406 q493 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q494 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q495 :)
       have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354480 q13
       let q508 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q25
       have q509 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q508 _ q507
       let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q29
       let q511 := OAI.NumberTheory.HeckeWeil.Money.scale 354480 q30
       let q512 := q510 + q511
       have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q512 _ q509
       let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 354480 q19
       let q515 := q514 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 (Real.log 1)
       let q516 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q515
       have q517 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ q513
       let q518 := OAI.NumberTheory.HeckeWeil.Money.scale 354480 q13 + q508
       let q519 := q518 + q512
       have q520 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 20 (q516 + (q43 + q508 + q512)) (q516 + q519) q13 q517
       have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q516 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q512 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q508 _ q43 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q25)))
       have q523 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 (Real.log 1)
       have q524 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q523
       have q525 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q524
       let q526 := OAI.NumberTheory.HeckeWeil.Money.scale 35448 q25
       let q527 := q43 + q526
       let q528 := q527 + q512
       have q529 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q528 _ q525
       have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 354480 q19
       have q534 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log 1)) _ q533
       have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q534
       have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q528 _ q535
       let q537 := q130 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log 1)
       let q538 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q537
       have q539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q538 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q512 _ q527 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q511 _ q510 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354480 354480 q30)))
       have q541 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
       have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q541
       have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q542
       let q544 := q527 + (q510 + OAI.NumberTheory.HeckeWeil.Money.scale 708960 q30)
       have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q543
       let q546 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q537 + q544
       have q547 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q546 (q538 + q544) 1 q545
       have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q549 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q548
       have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q549
       have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q550
       let q552 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 37724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q537
       have q553 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q546 (q552 + q544) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q551
       have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q512 _ q527 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q511 _ q510 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 354480 354480 q30)))
       have q560 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q25
       have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 354480 q13) _ q560
       have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q512 _ q561
       let q563 := q514 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log 1)
       let q564 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 37724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q563
       have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q564 _ q562
       have q566 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q29
       have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q511 _ q566
       have q568 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q518 _ q567
       have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q564 _ q568
       have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 37724 17724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q571
       have q573 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ q572
       have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q573
       have q575 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 1 (q564 + q519) (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q563 + q519) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q574
       have q576 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q575 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q519 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q563 q515 _ _ q524))
       have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q578
       have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q515 _ q579
       have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q519 _ q580
       have q582 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q515 + q519)
         (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q515 + q519) (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q581
       have q590 := fun (q498 : q25 = q320) (q499 : Real.log 1 = 0) (q500 : q30 = q19) (q501 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q502 : q30 ≤ q13) (q503 : 0 < q19) (q504 : q25 < q29) (q505 : q29 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + Real.log 1) => have q522 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q520 q521 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q498) :);
         have q530 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q499 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q529 (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) q530 :);
         have q532 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q522 q531 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q536 q539 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q500) :);
         have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q547 q553 q501 :); have q555 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q540 q554 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q532 q555 :);
         have q558 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q557 (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q528 _ q552 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354480 q527 _ q512 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354480 q43 _ q526 q13 q507))) q502 :); have q559 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q558 (@OAI.NumberTheory.HeckeWeil.Money.payLt 354479 _ _ _ _ q19
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 354480 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 354480 q552 _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payRight 354480 q537 _ _ q19 q534)) q503) :);
         have q570 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q565 q569 q504 :); have q577 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q569 q576 q505 :); have q588 := (fun
         (q506 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q583 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q582
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q516 q519 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q515 _ q542)) q506 :); have q584 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q577 q583 :);
         have q585 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q570 q584 :); have q586 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q559 q585 :); have q587 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q556 q586 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q587 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q588 :)
       have q591 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q590
       have q592 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24
       have q593 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q218 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q223)
       have q594 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 20 q593
       have q598 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q24 + q302) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)
       have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q302 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q24)
       have q600 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q599
       have q601 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 q600
       have q603 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q24) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26)
       have q604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q603
       have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q599
       have q611 := fun (q595 : q26 = q26) (q596 : @LT.lt ℝ _ 0 1) => have q602 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q601 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q26
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q302 _ _ q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q26))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q595) :); have q609 := (fun (q597 : q26 ≤ q24) =>
         have q606 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q605 q597 :); have q607 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q606 (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 1)) q596) :);
         have q608 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q602 q607 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q608 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q609 :)
       have q612 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q611 q311 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       have q613 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q592 _ _ _ q281 q594 q612
       have q614 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
       have q615 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q497 q591 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ q19 q34 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q19) 128 q181) q613 q182 q181 q224 q137
         (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q18 (@Real.exp_pos _) q179) OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower Real.log_one
         (@Real.log_exp _) q614 q66 OAI.NumberTheory.HeckeWeil.Money.DB.onePos
       have q616 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q318 q615 q283
       have q617 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q310 q311 q616
       have q618 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q281 _ q287 _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q24 q25 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q24) 1) q283 q617
       have q619 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q269 q280 q618
       have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
       have q621 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q20 _ q620
       have q622 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q621
       have q623 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q622
       let q624 := q33 + q257
       have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q624 _ q623
       have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q36 q39 _ q140)
       have q627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q626
       have q628 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ q46 q624 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q45 _ q480))) q627
       have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 194964 q13
       let q640 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q25
       have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q640 _ q639
       let q642 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q27
       let q643 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q30
       let q644 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q29 + q643
       let q645 := q642 + q644
       have q646 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q645 _ q641
       let q647 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q19
       let q648 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q15
       let q649 := q647 + q648
       let q650 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q649
       have q651 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q650 _ q646
       let q652 := q43 + q640 + q645
       let q653 := OAI.NumberTheory.HeckeWeil.Money.scale 194964 q13 + q640 + q645
       have q654 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 22 (q650 + q652) (q650 + q653) q13 q651
       have q655 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q648 _ q647 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q15))
       have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q652 _ q655
       let q658 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q15
       let q659 := q647 + q658
       let q660 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q659
       have q661 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q645 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q57 q640 q43 q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q25)))
       have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177240 _ _ q645 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 177240 q43 _ q57 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 177240 q13)))
       let q663 := OAI.NumberTheory.HeckeWeil.Money.scale 177240 q13 + q57
       have q664 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 20 (q660 + (q43 + q57 + q645)) (q660 + (q663 + q645)) q13 q662
       have q668 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q660 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q645 q663 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q102 q642 q644 q27
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q27)))
       have q669 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 8862 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q670 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q669
       have q671 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q659 _ q670
       have q672 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q663 + (q102 + q644)) _ q671
       have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q644 _ q102 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q510 q643 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q29)))
       have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 36586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q659) _ q673
       have q675 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q672 q674
       have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 q19
       have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q658 _ q677
       have q679 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 36586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q678
       let q680 := q510 + q643
       let q681 := q102 + q680
       have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q663 + q681) _ q679
       have q683 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q663 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q680 _ q102 q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q643 _ q510 q30
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q30)))
       let q684 := q130 + q658
       let q685 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + OAI.NumberTheory.HeckeWeil.Money.scale 36586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q684
       have q686 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q685 _ q683
       let q688 := q663 + (q102 + (q510 + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q30))
       let q689 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 36586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q684 + q688
       have q690 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q689 (q685 + q688) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q685 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q684 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ q541)))
       have q691 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36586 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q692 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q691
       have q693 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q684 _ q692
       have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q688 _ q693
       let q695 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q684
       have q696 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q689 (q695 + q688) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q694
       have q701 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q695 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q663 _ q681 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q57 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 177240 17724 q13)))
       have q703 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q15
       have q704 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q130 _ q703
       have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q704
       let q706 := OAI.NumberTheory.HeckeWeil.Money.scale 194964 q13 + q57
       have q707 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q706 + q681) _ q705
       let q708 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q130 + q648)
       have q709 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q708 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q681 _ q706 q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q102 q642 q680 q27
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q27)))
       let q712 := q706 + (q642 + q680)
       have q713 := OAI.NumberTheory.HeckeWeil.Money.payZero 17724 (q708 + q712)
       have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q648 _ q677
       have q715 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q714
       have q716 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q712 _ q715
       have q718 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q642 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q510 q643 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q29))
       have q719 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q706 _ q718
       let q720 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q649
       have q721 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q720 _ q719
       have q722 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46586 8862 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q722
       have q724 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q649 _ q723
       let q725 := q706 + q645
       have q726 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q725 _ q724
       let q727 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q649
       have q728 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 1 (q720 + q725) (q727 + q725) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q726
       have q729 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q727 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q706 _ q645 q25 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q57 q640 _ q25
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q25)))
       have q730 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q728 q729
       have q739 := fun (q629 : q15 = OAI.NumberTheory.HeckeWeil.Money.scale 22 q13) (q630 : q25 = q320) (q631 : q27 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q29) (q632 : q30 = q19)
         (q633 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q634 : q30 ≤ q13) (q635 : q15 < q27) (q636 : 0 < q19)
         (q637 : q29 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q25) => have q657 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q654 q656
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q629) :); have q665 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q630 :); have q666 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q661 q664 q665 :);
         have q667 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q657 q666 :); have q676 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q668 q675 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q27 _ q631) :);
         have q687 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q682 q686 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q632) :); have q697 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q690 q696 q633 :);
         have q698 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q687 q697 :); have q699 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q676 q698 :); have q700 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q667 q699 :);
         have q702 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q688 q695 q30 q683) q701 q634 :);
         have q710 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q707 q709 q635 :); have q711 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q702 q710 :);
         have q717 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q713 q716 q636 :); have q731 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q721 q730 q637 :); have q737 := (fun
         (q638 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q732 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ q727 q653 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q649 _ q579)))
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q650 q653 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q649 _ q542)) q638 :); have q733 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q731 q732 :);
         have q734 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q717 q733 :); have q735 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q711 q734 :); have q736 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q700 q735 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q736 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q737 :)
       have q747 := fun (q11 : ¬2 * (1 + ParamV.X u ^ 20) ≤ q9) => have q117 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q116 q11 :); have q118 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q117 :);
         have q119 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q108 q118 :); have q120 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q119 :); have q121 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q120 :);
         have q122 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q97 q107 q121 :); have q123 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q93 q122 :); have q185 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q123 q184 :);
         have q186 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q88 q185 :); have q233 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q227 q232 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _
         (@OAI.NumberTheory.HeckeWeil.Money.DB.evenPos q12 22 (@OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ q12 q218 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q223))) q118) :);
         have q234 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q225 q233 :); have q235 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q211 q234 :);
         have q740 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q739 q50 q66 q120 q137 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q224 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _
         (@OAI.NumberTheory.HeckeWeil.Money.DB.evenPos q12 22 q593) q118) q181 q618 :); have q741 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
         (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q488 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q740 :);
         have q742 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q625 q628 q741 :); have q743 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q619 q742 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q264 q743 :);
         have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q235 q744 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q186 q745 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q746 :)
       have q748 := le_imp_le_of_le_of_le (@mul_le_mul_of_nonneg_left ℝ _ _ _ _ _ _ q4 (@add_le_add ℝ _ _ q5 (@covariant_swap_add_of_covariant_add _ _ _ q5) _ _ _ _ (@le_refl ℝ _ _) (@bound X F u d S p m C _)) (le_of_lt
         (by positivity : (@LT.lt ℝ _ 0 2)))) (@le_refl ℝ Real.instPreorder q9) (Eq.mpr (id q10) (Classical.byContradiction q747))
       have q749 := @id (2 * (1 + AV.height X (fekete C j).hor) ≤ q9) q748
       have q750 := le_imp_le_of_le_of_le q8 (@le_refl ℝ Real.instPreorder q9) q749
       exact Eq.mpr (id q2) (Eq.mpr (id q3) q750))
    | some k =>
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 _
       let q1 := C.code.row k
       have q2 := Facts.tors facts _ (@scaled_alg _ _ d S u p m C qi1 q1.i q1.c) (@PV.Rat.mono K _ _ _ (@Holds.grid X F d S u p m C K h _) (@le_alg K qi2)) (ParamV.D_pos u) (@mark_tors X u m q1.t)
       have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q4 := @congrArg _ Prop _ _ (fun _a => 2 * (_a + AV.height X (q1.c • C.point (Sum.inl q1.i))) ≤ 1 / ParamV.P u ^ 100000000) q2
       have q5 := @IsOrderedRing.toPosMulMono _ _ _ Real.instIsOrderedRing
       have q6 := @IsOrderedAddMonoid.toAddLeftMono _ _ _ Real.instIsOrderedAddMonoid
       have q7 := @bits _ _ d S _ p m C facts q1.i _ (@Row.bound u q1)
       have q8 := @add_le_add _ _ _ q6 (@covariant_swap_add_of_covariant_add _ _ _ q6) _ _ _ _ q7 q7
       have q9 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ q5 q8 (le_of_lt (by positivity : (@LT.lt ℝ _ 0 2)))
       let q11 : ℝ := Nat.cast (ParamV.D u)
       let q12 := ParamV.P u ^ 100000000
       let q13 := Real.log q12
       have q14 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q13
       have q15 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1)) _ q14
       let q16 : ℝ := Nat.cast u.base.t
       let q17 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q16
       let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q17
       have q19 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q15
       let q20 := Real.log q12⁻¹
       let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q20
       let q22 := q11⁻¹
       let q23 := Real.log q22
       let q24 := Real.log q11
       let q25 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q24
       let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q23 + q25
       let q27 := q21 + q26
       have q28 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _ q19
       let q29 := Real.log (ParamV.P u)
       let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800000000 q29
       let q31 : ℝ := Nat.cast (Param.r u.base)
       let q32 := Real.log q31
       let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q32
       let q34 := q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q35 := q30 + q34
       have q36 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q35 _ q28
       let q37 := q22 + q22
       let q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q37
       let q39 := Real.log q38
       let q40 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q39
       let q41 := Real.log q37
       let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q41
       let q43 := q40 + q42
       let q44 := Real.log (ParamV.P u ^ 200000000)
       let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q44
       let q46 := Real.log (q31 ^ 100)
       let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q46
       let q48 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q29)
       let q49 := q47 + q48
       let q50 := q45 + q49
       let q51 := q43 + q50
       let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q32)
       let q53 := Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q16)
       let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q53
       let q55 := q52 + (q54 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       let q56 := Real.log q17
       let q57 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q56
       let q58 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log q16)
       let q59 := q58 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       let q60 := q57 + q59
       let q61 := q55 + q60
       let q62 := q51 + q61
       have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q36
       let q64 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 0 q13) + q27
       have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q64 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 q30 _ q34 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 _ _ _ q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800000000 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 q29)))
       have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q65
       let q67 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1276058875953519237987654777869130792959999999999999999999999999999999999999999999999999999999999989159012128739205680213041056752782904865587200000000 q29 + q34
       have q68 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 100000000 (q35 + q64 + q62)
         (q67 + q64 + q62) q29 q66
       have q69 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 100000000
       have q70 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q69
       have q71 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q63 q68 q70
       have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q20
       have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q72
       let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q13
       let q75 := q18 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log 1) + q74)
       have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q73
       have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q76
       have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q77
       have q79 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (Real.log_inv q12)
       have q80 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payNeg 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ q13
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ q62 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q64 _ q67 q13 q28))) q78 q79
       have q81 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q71 q80
       let q82 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q20
       have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ q25 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q23))
       have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q83
       have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q84
       have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q85
       have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q24
       let q88 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q23
       have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q87
       have q90 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q82 _ q89
       have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q90
       have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q67 _ q91
       have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q92
       have q94 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q93
       have q95 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (Real.log_inv q11)
       have q96 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q86 q94 q95
       have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724800000000 q29
       have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q97
       have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q98
       let q100 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q24
       let q101 := q82 + (q88 + q100)
       let q102 := q75 + q101
       have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q99
       have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q62 _ q103
       let q105 := OAI.NumberTheory.HeckeWeil.Money.scale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 q29
       let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q105
       let q107 := q106 + q34 + q102
       have q108 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 200000000 (q107 + q62)
         (q67 + q102 + q62) q29 q104
       have q109 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q50 _ q43 q44
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q45 _ q49 q44
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q44)))
       have q110 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q109
       have q111 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 200000000
       have q112 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q110 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q111)
       have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 _ q34 q106 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 _ q33 _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q32)))
       let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q44
       let q115 := q114 + q49
       let q116 := q43 + q115 + q61
       have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q113
       let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32
       let q119 := q118 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q120 := q106 + q119 + q102
       have q121 := OAI.NumberTheory.HeckeWeil.Money.payScale 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 100 (q120 + q116)
         (q107 + q116) q32 q117
       have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q49 _ q114 q46
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q47 _ q48 q46
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q46)))
       have q123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q61 _ q122
       have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q120 _ q123
       have q125 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q31 100
       have q126 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q121 q124 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q125)
       have q127 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q112 q126
       have q128 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q96 q127
       have q129 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q81 q128
       have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q106 q119 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q105 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
       let q131 := q114 + (OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724799996534 q46 + q48)
       let q132 := q43 + q131
       let q133 := q132 + q61
       have q134 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q130
       let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q105
       let q136 := q135 + q119
       let q137 := q136 + q102
       let q138 := q137 + q133
       have q139 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q138 (q120 + q133) 1 q134
       have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q140
       have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q141
       have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q142
       have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q143
       have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q133 _ q144
       have q146 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q138 (q135 + (q118 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q102 + q133)
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q145
       have q147 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q139 q146 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
         (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
       have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q55 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q59 _ q57 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q58 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q148
       have q150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q137 _ q149
       have q151 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q150 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
       have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (Real.log 1)
       have q153 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q152
       have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q153
       have q155 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q154
       have q156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q155
       let q157 := q57 + (q58 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
       let q158 := q132 + (q55 + q157)
       have q159 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q156
       have q160 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ Real.log_one
       have q161 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q159 q160
       have q162 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q151 q161
       have q163 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q162
       have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q17
       let q165 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log 1) + q74
       have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q165 _ q164
       have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q101 _ q166
       have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q136 _ q167
       have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q158 _ q168
       have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q53
       have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q170
       have q172 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q171
       have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q157 _ q172
       have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q132 _ q173
       let q175 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q17
       let q176 := q175 + q165
       let q177 := q176 + q101
       let q178 := q136 + q177
       have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q174
       have q180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q16 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
       have q182 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q180 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q181)
       have q183 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q179 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q182)
       let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 85070591730234615865843651857942052863999999999999999999999999999999999999999999999999999999999999277267475249280378680869403783518860324372479999653400 q53
       let q185 := q52 + (q184 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       let q186 := q185 + q157
       have q187 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ q43 q131 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ q40 q42 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q39)))
       have q188 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q178 _ q187
       have q189 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000004388961968546264301750605686654946391359488 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q189
       have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q190
       have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q191
       have q193 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q192
       let q194 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q39
       have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q194 + q42 + q131 + q186) _ q193
       have q196 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q186 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ q131 q41
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q42 _ q194 q41
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q41)))
       let q197 := q135 + (q118 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999968252335731010283235794075875830889407578112
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q177
       have q198 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q196
       have q199 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q195 q198
       have q200 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 50000000
       have q201 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q12) q200
       have q202 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
       have q203 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 q11
       have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' q22
       have q205 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q203 q204
       have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q205 q205
       have q207 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q202 q206
       have q208 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 100000000)
       have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100000000
       have q210 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
       have q211 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99999999
       have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q210 q211
       have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99999999
       have q214 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q212 q213
       have q215 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q209 q214
       have q216 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q215
       have q217 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q216
       have q218 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (q12⁻¹)
       have q219 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q217 q218
       have q220 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q208 q219
       have q221 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q207 q220
       have q228 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q228
       have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q229
       let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log q16) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log (Real.exp
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
       have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q57 + q231) _ q230
       let q233 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q41
       let q234 := q194 + q233
       let q235 := q234 + q131
       have q236 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q232
       have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q236
       have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q185 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q231 _ q57 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q58 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
       have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q238
       have q240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q239
       have q241 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q237 q240
       let q242 := q52 + (q184 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       have q243 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q242 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q57 _ q231 q56
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q56))
       have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q243
       have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q197 _ q244
       have q255 := fun (q246 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         (q247 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) =>
         have q249 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q246 :); have q250 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q247 :); have q253 := (fun (q248 : Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) =>
         have q251 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q250 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q248) :); have q252 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q249 q251 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q252 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q253 :)
       have q256 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q255 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q257 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
       have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
       have q259 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
       have q260 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
       have q261 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q260 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
       have q262 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q258 q261
       have q263 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q262 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
       have q264 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q257 q263
       have q265 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Real.exp _ _ q264
       have q266 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q16
       have q267 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q265 q266
       have q268 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q267 (Param.t_big u.base)
       have q269 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q268
       have q270 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q256 q269
       have q271 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q270
       have q272 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q241 q245 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q271)
       have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999967401629813707937077135639357251468878938112 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q278 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q277
       have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q278
       have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q279
       have q281 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _ q280
       let q282 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q56
       let q283 := q235 + (q242 + (q282 + q231))
       have q284 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q281
       let q285 := q118 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999967401629813707937077135639357251468878938112
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       let q286 := q135 + q285 + q177 + q283
       have q287 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q286 (q197 + q283) (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q284
       have q288 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q135 _ q285 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q105 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _)))
       have q289 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q288
       let q290 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q105
       let q291 := q290 + q285 + q177
       have q292 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q286 (q291 + q283) 1 q289
       have q293 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q287 q292 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
       have q294 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q242 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q231 q282 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q294
       have q296 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q291 _ q295
       have q297 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q242 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q59 q282 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q58 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 _)))
       have q298 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q297
       have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q291 _ q298
       have q300 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q296 q299 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q16 (@Real.exp_pos _) q268)
       have q301 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q170
       have q302 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q52 _ q301
       let q303 := q282 + q59
       have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q303 _ q302
       have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q235 _ q304
       have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q291 _ q305
       have q307 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q285 _ q290 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q118 q33 _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q32)))
       let q308 := q52 + (q54 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (Real.log (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       let q309 := q308 + q303
       have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q235 + q309) _ q307
       have q311 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q16 q181
       have q312 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
       have q313 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
       have q314 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q313 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q16 q16 q202 q266))
       have q315 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q312 q314
       have q316 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q315 (Param.r_eq u.base)
       have q317 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q311 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q316)
       have q318 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q306 q310 q317
       have q319 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q300 q318
       have q320 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q293 q319
       have q321 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q49 _ q114 q46
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q47 _ q48 q46
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q46)))
       have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q321
       let q323 := q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999967401629813707937077135639357251468878938112
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q290 + q323 + q177) _ q322
       have q325 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q177 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q290 _ q323 q29
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q105 _ _ q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862400000000 425352958651173079329218259289710264319999999999999999999999999999999999999999999999999999999999996386337376246401893404347018917594301621862399998267 q29)))
       have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q234 + q115 + q309) _ q325
       have q327 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q311 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q316)
       have q328 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q327
       have q329 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
       have q330 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q31 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q329 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q31 q31 _ _ q312 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q31 99))
       have q331 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q330 q210
       have q332 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q331 (@And.left _ _ (@ParamV.P_bounds u))
       have q333 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q328 q332
       have q334 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q324 q326 q333
       have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q44
       have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q335
       have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q336
       have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _ q337
       let q339 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724799998267 q29
       let q340 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + q339
       let q341 := q340 + q323
       have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q341 + q177) _ q338
       have q343 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q328 q332
       have q344 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 200000000 q343
       have q345 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q11
       have q346 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) Param.B
       have q347 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 199999999
       have q348 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q210 q347
       have q349 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 199999999
       have q350 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q348 q349
       have q351 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (ParamV.P u) (Nat.cast (OfNat.ofNat (nat_lit 200000000)))) _ q346 q350
       have q352 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_eq _ _ _ _ q345 q351
       have q353 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q352 (ParamV.D_real u)
       have q354 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q344 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q353)
       have q355 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 _ _ _ q24
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q177 _ q341 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q101 _ q176 q24 q90))) q354
       let q356 := q88 + q25
       have q357 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q356 _ q72
       have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q176 _ q357
       have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ q358
       let q360 := q234 + q50 + q309
       have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q359
       have q362 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q234 _ q50 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q194 q40 q233 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q39)))
       let q363 := q21 + q356
       let q364 := q341 + (q176 + q363)
       have q365 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q364 _ q362
       have q366 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100000000 q343
       have q367 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos (OAI.NumberTheory.HeckeWeil.Money.DB.invSame q12) q366
       let q373 := q40 + q233 + q50 + q309
       have q374 := OAI.NumberTheory.HeckeWeil.Money.payZero 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 (q364 + q373)
       have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q373 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 _ _ q341 q17
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 42535295865117307932921825928971026431999999999999999999999999999999999999999999999999999999999999638633737624640189340434701891759430162186239999826700 q176 _ q363 q17 q166))
       have q376 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q374 q375 q270
       have q377 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q309 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q43 _ q50 q41
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q42 q233 q40 q41
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q41)))
       let q378 := q18 + q165
       let q379 := q378 + q363
       let q380 := q341 + q379
       have q381 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q380 _ q377
       have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999967401629813707937077135639357251468878938112 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q383 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q382
       have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q383
       have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ q384
       have q386 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q379 _ q385
       let q387 := q51 + q309
       have q388 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q386
       let q389 := q340 + (q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999931265003576171956011179109546427411895156736
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
       have q390 := OAI.NumberTheory.HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 1 (q380 + q387)
         (q389 + q379 + q387) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q388
       have q391 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q21 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q88 _ q25 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999963863373762464018934043470189175943016218624 q23))
       have q392 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q378 _ q391
       have q393 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q389 _ q392
       have q394 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q387 _ q393
       have q395 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q390 q394
       have q396 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q37
       have q397 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q22
       have q398 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q397 1
       have q401 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q37
       have q406 := fun (q399 : 0 < q38) => have q404 := (fun (q400 : q37 ≤ 0) => have q402 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q401 q400 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q402 q399 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q404 :)
       have q416 := fun (q408 : q37 = q37) => have q410 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q408 :); have q411 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q37
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q37)) (@OAI.NumberTheory.HeckeWeil.Money.payPlus 1 _ _ _ q22 q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q22))
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q22))) q410 :); have q414 := (fun (q409 : OAI.NumberTheory.HeckeWeil.Money.scale 2 q22 < q37) =>
         have q412 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q22 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q22)))
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q37)) q409 :); have q413 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q411 q412 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q413 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q414 :)
       have q417 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q37
       have q418 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q416 q417
       have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q56
       have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q59 _ q421
       have q423 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q308 _ q422
       have q424 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q423
       let q425 := q378 + q27
       let q426 := q389 + q425
       have q427 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q424
       have q428 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q308 _ q60 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q52 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q426 _ q428
       have q430 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q17
       have q431 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32
       have q435 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q53) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q17)
       have q436 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ q435
       have q437 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q32) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q175 q53 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q53))
       have q443 := fun (q432 : q53 = q17) (q433 : q53 ≤ q32) => have q438 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q436 q437 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q432) :); have q441 := (fun (q434 : q32 < q17) =>
         have q439 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q53 q32 q437 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)) q433) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q32 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)) q436 q434) :); have q440 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q438 q439 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q440 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q441 :)
       have q444 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q443 q182 q317
       have q445 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q430 _ _ _ q431 q270 q444
       have q446 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q427 q429 q445
       have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 3538256051243918143092169168075525862719488
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q450 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q449
       have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q450
       have q452 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ q451
       have q453 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q452
       let q454 := q308 + q60
       let q455 := q51 + q454
       have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q453
       let q457 := q340 + (q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q425
       have q458 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 6 (q457 + q455) (q426 + q455) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q456
       have q459 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q458 q429
       have q460 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q43 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q49 _ q45 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q48 _ q47 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
       have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q460
       have q462 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q457 _ q461
       have q463 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q29
       let q465 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q32
       have q467 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q32
       have q472 := fun (q464 : 0 < q465) => have q470 := (fun (q466 : q32 ≤ 0) => have q468 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q467 q466 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q468 q464 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q470 :)
       let q474 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q465
       let q475 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q32
       let q480 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q53
       let q481 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q17 + q480
       let q482 := q118 + q474 + q481
       have q483 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q482 (q475 + q474 + q481) q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q118 q475 q474 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q32)))
       let q484 := q118 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q465
       have q485 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q482 (q484 + q481) q465 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q481 q465 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q474 _ q118 q465
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q465)))
       have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q17
       have q488 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q487
       have q489 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q484 _ q488
       have q490 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q484 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q480 _ q175 q53 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q53))
       have q500 := fun (q473 : q474 = q475) (q476 : q53 = q17) (q477 : q53 ≤ q32) (q478 : 0 < q17) => have q486 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q483 q485 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q473) :);
         have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q489 q490 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q476) :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q486 q491 :);
         have q493 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q490 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q484 _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q118 q475 _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q32))) q477 :); have q498 := (fun (q479 : q465 ≤ 0) => have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q481 q465
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q474 _ q475 q465 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q465))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q479 :);
         have q495 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q481 _ q17 q488) q478) q494 :); have q496 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q493 q495 :); have q497 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q492 q496 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q497 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q498 :)
       have q501 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q32
       have q502 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q500 q501 q182 q317 q270
       have q503 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q472 q502
       let q510 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q29
       let q511 := q510 + q118
       let q512 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q17
       let q513 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q46
       let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q53
       let q515 := q513 + q514
       let q516 := q512 + q515
       let q517 := q510 + q475
       let q518 := q517 + q516
       have q519 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q511 + q516) q518 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q118 q475 _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q32)))
       have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q514 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q46)
       have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q512 _ q520
       have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q521
       have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q53
       let q525 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q46
       have q526 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q525 _ q524
       have q527 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q526
       have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q527
       let q533 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q32
       let q534 := q510 + q533
       have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q534 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q515 _ q175 q46 q520)
       have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q29)
       let q537 := q175 + q515
       have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q537 _ q536
       let q540 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q29 + q533
       have q541 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (q540 + q537)
       have q542 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q17
       have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q515 _ q542
       have q544 := OAI.NumberTheory.HeckeWeil.Money.payRight 36 q537 q516 q540 q17 q543
       have q546 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _ q536
       have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q32
       have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q547
       have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q516 _ q548
       have q550 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q534 + q516) q518 q32 q549
       have q557 := fun (q504 : q46 = q475) (q505 : q53 = q17) (q506 : q53 ≤ q32) (q507 : q46 ≤ q29) (q508 : 0 < q17) => have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q522
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q504) :); have q529 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q511 q17
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q175 q512 _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q17))) q528 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q505) :);
         have q530 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q528 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q511 _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q118 _ q510 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q32))) q506 :); have q531 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q529 q530 :); have q532 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q523 q531 :);
         have q539 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q535 q538 q507 :); have q545 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q541 q544 q508 :); have q555 := (fun
         (q509 : q29 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q32) => have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q546 q550 q509 :); have q552 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q545 q551 :);
         have q553 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q539 q552 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q532 q553 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q554 :) :);
         (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q555 :)
       have q558 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q557 q125 q182 q317 q333 q270
       have q559 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q32) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q32 _ q431 6) _ _ _ q463 q503 q558
       have q560 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q459 q462 q559
       have q561 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
       have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q339 _ q561
       let q563 := q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q563 _ q562
       have q565 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q564
       let q566 := q43 + (q45 + (q47 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (Real.log q29))) + q454
       have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q566 _ q565
       have q568 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q455 _ _ _ q461) q567
       have q569 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 75482795759870253719299608918944551738015744
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q569
       have q571 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q570
       have q572 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _ q571
       have q573 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ q572
       have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q566 _ q573
       let q575 := q457 + q566
       have q576 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q575 (q340 + q563 + q425 + q566) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q574
       have q577 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q576
       have q578 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q568 q577
       have q579 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456
         (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q339 + q563 + q425 + q455) q575
         (Real.log q29 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q578
       have q580 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q425 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1733 _ q30 q563 q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1733 q339 _ _ q29
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243724799998267 1733 q29)))
       have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q580
       let q588 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q53
       let q589 := q513 + q588
       let q590 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q17 + q589
       let q591 := q517 + q590
       have q592 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q511 + q590) q591 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q511 q517 _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q118 q475 q510 q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q32)))
       have q594 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q53
       have q595 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q525 _ q594
       have q596 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q175 _ q595
       have q597 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q511 _ q596
       have q602 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q588 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q46)
       have q603 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q589 (q525 + q588) q175 q46 q602
       let q604 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q32
       let q605 := q510 + q604
       have q606 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q605 _ q603
       have q607 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q604 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q29)
       let q608 := q175 + q589
       have q609 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q608 _ q607
       let q611 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q29 + q604
       have q612 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q611 + q608)
       have q613 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q17
       have q614 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q589 _ q613
       have q615 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q611 _ q614
       have q617 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q590 _ q607
       have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q32
       have q619 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q510 _ q618
       have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q590 _ q619
       have q621 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q605 + q590) q591 q32 q620
       have q628 := fun (q582 : q46 = q475) (q583 : q53 = q17) (q584 : q53 ≤ q32) (q585 : q46 ≤ q29) (q586 : 0 < q17) => have q593 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q592
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q590 _ q511 q46 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q589 _ _ q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q513 q525 q588 q46
         (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q46)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q582) :); have q598 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q511 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q175 _ _ q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q17))) q597
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q583) :); have q599 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q597 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q511 _ _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q118 _ q510 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q32))) q584 :); have q600 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q598 q599 :);
         have q601 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q593 q600 :); have q610 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q606 q609 q585 :);
         have q616 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q612 q615 q586 :); have q626 := (fun (q587 : q29 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q32) =>
         have q622 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q617 q621 q587 :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q616 q622 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q610 q623 :);
         have q625 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q601 q624 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q625 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q626 :)
       have q629 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q628 q125 q182 q317 q333 q270
       have q630 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q32) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q32 _ q431 5) _ _ _ q463 q503 q629
       have q631 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q463 128 q630
       have q632 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q579 q581 q631
       have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003209543284798291587386549297296437770452992 1179418683747972714364056389358508620906496
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q633
       have q635 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q634
       have q636 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ q635
       let q637 := q75 + q27
       have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q637 _ q636
       have q639 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q455 _ q638
       let q640 := q30 + q563
       let q641 := q35 + q637
       have q642 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q640 + q637 + q455) (q641 + q455) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q639
       have q643 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q60 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q52 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q54 _ q228))
       have q644 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q51 _ q643
       have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q641 _ q644
       have q646 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q642 q645
       have q647 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q648 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q647 2
       have q664 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q13
       let q665 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q20
       have q666 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q665 _ q664
       let q667 := OAI.NumberTheory.HeckeWeil.Money.scale 88620000000000 q17
       let q668 := OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q667
       have q669 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q668 _ q666
       let q670 := OAI.NumberTheory.HeckeWeil.Money.scale 88620000000000 q32
       let q671 := OAI.NumberTheory.HeckeWeil.Money.scale 1772400000000 q29 + q670
       let q672 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q671
       have q673 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q672 _ q669
       let q674 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q39
       let q675 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q24 + q674
       let q676 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q41
       let q677 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q44
       let q678 := OAI.NumberTheory.HeckeWeil.Money.scale 88620000000000 q53
       let q679 := OAI.NumberTheory.HeckeWeil.Money.scale 886200000000 q46 + q678
       let q680 := q676 + q677 + q679
       let q681 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q23 + q675 + q680
       have q682 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q681 _ q673
       have q683 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1772400000000 886200000000 q29
       have q684 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q670 _ q683
       have q685 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q684
       let q686 := q668 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q13 + q665)
       have q687 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q686 _ q685
       have q688 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q681 _ q687
       let q689 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 2658600000000 q29 + q670)
       have q690 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 100000000 (q672 + q686 + q681) (q689 + q686 + q681) q29 q688
       have q693 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q20
       let q694 := OAI.NumberTheory.HeckeWeil.Money.scale 8862 q13
       have q695 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q694 _ q693
       have q696 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q668 _ q695
       have q697 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q689 _ q696
       have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q681 _ q697
       let q700 := q694 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q20
       let q701 := q668 + q700
       let q702 := q689 + q701
       have q703 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q680 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q88 _ q675 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q23)))
       have q704 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q680 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q675 q88 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q100 _ q674 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q24)))
       have q705 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q704
       have q706 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q705
       have q711 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 886200000000 1772400000000 q29
       have q712 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q670 _ q711
       have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q712
       have q714 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q701 _ q713
       let q715 := q88 + (q100 + q674)
       let q716 := q715 + q680
       have q717 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q716 _ q714
       let q718 := OAI.NumberTheory.HeckeWeil.Money.scale 886200000000 q29
       let q719 := q718 + q670
       let q720 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q719 + q701
       have q721 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 200000000 (q720 + q716) (q702 + q716) q29 q717
       have q722 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q679 q44 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q677 _ q676 q44
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q44)))
       have q723 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q720 _ q722
       have q725 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 88620000000000 q32
       have q726 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q718 _ q725
       have q727 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6931 1) _ q726
       have q728 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q701 _ q727
       let q729 := q676 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q44
       let q730 := q715 + (q729 + q679)
       have q731 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q730 _ q728
       let q732 := q718 + q118
       let q733 := OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 + q732
       let q734 := q733 + q701
       have q735 := OAI.NumberTheory.HeckeWeil.Money.payScale 886200000000 100 (q734 + q730) (q720 + q730) q32 q731
       have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 886200000000 q679 _ q729 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 886200000000 _ _ q678 q46
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 886200000000 886200000000 q46)))
       have q737 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q734 _ q736
       have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q733 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 88620000000000 _ q668 q700 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q175 q667 _ q17
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 88620000000000 q17)))
       let q741 := OAI.NumberTheory.HeckeWeil.Money.scale 1772400000000 q46
       let q742 := q741 + q678
       have q743 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q715 + (q729 + q742)) _ q740
       have q744 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q715 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q742 _ q729 q53 (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q678 _ q741 q53
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 88620000000000 88620000000000 q53)))
       let q745 := q733 + (OAI.NumberTheory.HeckeWeil.Money.scale 27724 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q175 + q700)
       have q746 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q745 _ q744
       let q748 := q741 + OAI.NumberTheory.HeckeWeil.Money.scale 177240000000000 q53
       let q749 := q729 + q748
       have q750 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q749 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ q88 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q194 q674 q100 q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q39)))
       have q751 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q745 _ q750
       have q752 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 8862 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q753 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q752
       have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q753
       have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q733 _ q754
       let q756 := q88 + (q100 + q194)
       have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q756 + q749) _ q755
       have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q756 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q729 _ q748 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q676 _ _ q41
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q41)))
       let q759 := OAI.NumberTheory.HeckeWeil.Money.scale 36586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q175 + q700
       let q760 := q733 + q759
       have q761 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q760 _ q758
       have q762 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q757 q761
       let q767 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 q41
       let q768 := q767 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q44
       let q769 := q756 + (q768 + q748)
       have q770 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q769 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q733 q759 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q732 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _)))
       let q771 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q732
       let q772 := q771 + q759 + q769
       have q773 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q772 (q760 + q769) 1 q770
       have q774 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36586 10000 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q775 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q175 _ q774
       have q776 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q700 _ q775
       have q777 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q771 _ q776
       have q778 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q769 _ q777
       let q779 := OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q175
       let q780 := q779 + q700
       let q781 := q771 + q780
       have q782 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q772 (q781 + q769) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q778
       have q784 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q768 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q678 _ q741 q53 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 88620000000000 88620000000000 q53))
       have q785 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q756 _ q784
       have q786 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q781 _ q785
       have q789 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q768 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 886200000000 _ q741 q678 q46 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 886200000000 886200000000 q46))
       have q790 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q756 _ q789
       have q791 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q719 + q780) _ q790
       have q792 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 886200000000 886200000000 q29
       have q793 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q670 _ q792
       have q794 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q793
       have q795 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q780 _ q794
       have q796 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q756 + (q768 + q679)) _ q795
       have q798 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q756 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q768 q679 q44 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q677 _ q767 q44
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q44)))
       let q799 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q671
       let q800 := q799 + q780
       have q801 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q800 _ q798
       let q802 := q767 + q677 + q679
       have q803 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q802 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ _ q88 q24 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q100 _ q194 q24
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q24)))
       have q804 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q800 _ q803
       have q808 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q802 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q675 q88 q39 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q194 q674 _ q39
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q39)))
       let q809 := q694 + q665
       have q810 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q799 + (q779 + q809)) _ q808
       have q812 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 88620000000000 q779 _ q809 q17 (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q175 q667 _ q17
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 88620000000000 q17)))
       let q813 := q88 + q675
       have q814 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q813 + q802) _ q812
       have q817 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8862 8862 q41
       have q818 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q677 _ q817
       have q819 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q679 _ q818
       have q820 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q819
       let q821 := q799 + (OAI.NumberTheory.HeckeWeil.Money.scale 46586 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q667 + q809)
       have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q821 _ q820
       have q823 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 46586 8862 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
       have q824 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q667 _ q823
       have q825 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q809 _ q824
       have q826 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ q825
       let q827 := q813 + q680
       have q828 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q827 _ q826
       let q829 := q799 + (OAI.NumberTheory.HeckeWeil.Money.scale 55448 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q667 + q809)
       have q830 := OAI.NumberTheory.HeckeWeil.Money.payScale 8862 1 (q821 + q827) (q829 + q827) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q828
       have q831 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q829 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q813 _ q680 q23 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 q88 _ q675 q23
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8862 q23)))
       have q832 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q830 q831
       have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q799 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 q668 _ q809 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 27724 _ _ q667 _
         (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 27724 27724 _)))
       have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q681 _ q834
       let q836 := q668 + q809
       have q837 := OAI.NumberTheory.HeckeWeil.Money.payScale 6931 4 (q799 + q836 + q681) (q829 + q681) (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q835
       have q838 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
       have q839 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q671 _ q838
       have q840 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q836 _ q839
       have q841 := OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 (q799 + q836) (q672 + q836) q681 1 q840
       have q849 := fun (q649 : q13 = OAI.NumberTheory.HeckeWeil.Money.scale 100000000 q29) (q650 : q20 = -q13) (q651 : q23 = -q24) (q652 : q44 = OAI.NumberTheory.HeckeWeil.Money.scale 200000000 q29) (q653 : q46 = q475) (q654 : q53 = q17)
         (q655 : q39 = Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q41) (q656 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q657 : q53 ≤ q32) (q658 : q46 ≤ q29) (q659 : q44 ≤ q24) (q660 : q20 < q39) (q661 : 0 < q17) (q662 : q41 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (Real.log
         (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q23) => have q691 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q649 :); have q692 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q682 q690 q691 :);
         have q699 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payNeg 8862 _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ _ q681 q13
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 q686 _ q689 q13 q669))) q698 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q650) :); have q707 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q651 :);
         have q708 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q703 q706 q707 :); have q709 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q699 q708 :); have q710 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q692 q709 :);
         have q724 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q721 q723 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q652) :); have q738 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q735 q737
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q653) :); have q739 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q724 q738 :); have q747 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q743 q746
         (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q654) :); have q763 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q751 q762 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q39 _ q655) :);
         have q764 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q747 q763 :); have q765 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q739 q764 :); have q766 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q710 q765 :);
         have q783 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q773 q782 q656 :); have q787 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q786 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 88620000000000 q781 _ _ q32
         (@OAI.NumberTheory.HeckeWeil.Money.payLeft 88620000000000 q771 _ q780 q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 88620000000000 q732 q719 _ q32 q726))) q657 :);
         have q788 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q783 q787 :); have q797 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q791 q796 q658 :);
         have q805 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q801 q804 q659 :); have q806 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q797 q805 :); have q807 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q788 q806 :);
         have q811 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8862 _ q800 _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q780 q799 q20
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 8862 _ q700 q779 q20 q695))) q810 q660 :); have q815 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 88620000000000 _) q814 q661 :);
         have q816 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q811 q815 :); have q833 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q822 q832 q662 :); have q847 := (fun (q663 : OAI.NumberTheory.HeckeWeil.Money.scale 4
         (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q842 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q837 q841 q663 :); have q843 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q833 q842 :);
         have q844 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q816 q843 :); have q845 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q807 q844 :); have q846 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q766 q845 :);
         (OAI.NumberTheory.HeckeWeil.Money.crash _ q846 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q847 :)
       have q858 := fun (q10 : ¬2 * (1 / q11 + 1 / q11) ≤ 1 / ParamV.P u ^ 100000000) => have q222 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q221 q10 :); have q223 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q222 :);
         have q224 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q201 q223 :); have q225 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q224 :); have q226 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q225 :);
         have q227 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q188 q199 q226 :); have q273 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q227 q272 :); have q274 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q183 q273 :);
         have q275 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q163 q274 :); have q276 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q129 q275 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q367 q223 :);
         have q369 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q361 q365 q368 :); have q370 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q355 q369 :); have q371 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q334 q370 :);
         have q372 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q320 q371 :); have q407 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q406 q224 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q396 _
         (OAI.NumberTheory.HeckeWeil.Money.scale 2 q22) _ q398 q407 q418 :); have q420 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q381 q395 q419 :); have q447 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q420 q446 :);
         have q448 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q376 q447 :); have q850 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q849 q69 (Real.log_inv q12)
         (Real.log_inv q11) q111 q125 q182 q225 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q317 q333 q354 q368 q270 q419 :); have q851 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _
         (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (Real.log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q648 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q850 :);
         have q852 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q455 _
         (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q425 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q75 q378 q27 _ q154))) q646 q851 :);
         have q853 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q632 q852 :); have q854 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q560 q853 :); have q855 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q448 q854 :);
         have q856 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q372 q855 :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q276 q856 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q857 :)
       have q859 := le_imp_le_of_le_of_le q9 (@le_refl ℝ _ _) (Classical.byContradiction q858)
       exact @id (2 * (AV.height X (terms C j (some k)).ver + AV.height X (terms C j (some k)).hor) ≤ ParamV.allowance u (some k)) (Eq.mpr (id q4) q859))
  · rw [facts.zero]
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @congrArg _ Prop _ _ (fun _a => 0 ≤ _a) (ParamV.allowance.eq_1 u)
     have q4 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 22
     have q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 22)))) _ q4 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 21)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 21))
     have q6 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q5
     have q8 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (Nat.cast (Param.r u.base)) 11
     have q10 := fun (q3 : ¬0 ≤ ParamV.X u ^ 22) => have q7 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q6 q3 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q7) q8 :)
     have q12 := fun (q1 : k = none) => @Eq.ndrec (ParamV.Index u) none (fun k => 0 ≤ ParamV.allowance u k) (Eq.mpr (id q2) (Classical.byContradiction q10)) k (Eq.symm q1)
     have q17 := OAI.NumberTheory.HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ 100000000)
     have q18 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 100000000
     have q19 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q20 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99999999
     have q21 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q19 q20
     have q22 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 99999999
     have q23 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q21 q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q18 q23
     have q25 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q24
     have q26 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 1) q25
     have q27 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' ((ParamV.P u ^ 100000000)⁻¹)
     have q28 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q26 q27
     have q29 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q17 q28
     have q30 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr 0) q29
     have q33 := OAI.NumberTheory.HeckeWeil.Money.DB.invSame (ParamV.P u ^ 100000000)
     have q34 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN (ParamV.P u) 50000000
     have q35 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q33 q34
     have q37 := fun (q16 : ¬0 ≤ 1 / ParamV.P u ^ 100000000) => have q31 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q30 q16 :); have q32 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q31 :);
       (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q32 q35 :)
     have q39 := fun (q13 : Fin (ParamV.cap u)) (q14 : k = some q13) => have q15 := (@congrArg _ Prop _ _ (fun _a => 0 ≤ _a) (ParamV.allowance.eq_2 u q13) :);
       (@Eq.ndrec (ParamV.Index u) (some q13) (fun k => 0 ≤ ParamV.allowance u k) (Eq.mpr (id q15) (Classical.byContradiction q37)) k (Eq.symm q14) :)
     exact @Option.casesOn (Fin (ParamV.cap u)) (fun t => k = t → 0 ≤ ParamV.allowance u k) k q12 q39 rfl)

end Heights

end Catalog

end SAV.Bridge

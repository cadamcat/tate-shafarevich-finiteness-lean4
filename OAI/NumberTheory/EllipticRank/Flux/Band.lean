-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Peak
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

open HX.Obj
namespace Menu
variable (d : Menu p)

/-- Leakage below activation precision. -/
def Guarded (x : p.V.Sector) :=
  ∀ {f}, Moves p.base p.base f → activateScale.Tiny ((x.image f).totalLeak x).val

/-- Selected band. South and north both stable under moves (through activation scale).
North is a peak; the potential drop to south is through fee scale
at most mass difference times a small factor,
yet left score improvement from south to north (throughput) is significant. -/
structure Band (d : Menu p) where
  n : p.V.Sector
  s : p.V.Sector
  tilt : z.G.R
  le : s ≤ n
  peak : d.Peak tilt p.base n
  floor :
    (d.pot tilt p.base n - d.pot tilt p.base s).val ≤ₐ[feeScale.v]
      ((n.mass - s.mass) / tier z 6).val
  gain :
    (n.mass - s.mass)/8 + p.V.dim/(40*tier z 6) ≤
      d.left tilt p.base n.lo - d.left tilt p.base s.lo
  guarded_n : Guarded n
  guarded_s : Guarded s
  tint : 0 ≤ tilt ∧ tilt ≤ 1

/-- Boundary marker. -/
structure Anchored (t : z.G.R) (x : p.V.Sector) : Prop where
  peak : d.Peak t p.base x
  extend {y} : x ≤ y → d.Peak t p.base y → Guarded y

theorem anchor_zero : d.Anchored 0 ⊤ where
  peak := d.peak_zero p.base_rated
  extend h _ := by
    rw [top_le_iff.mp h]
    intro f _
    simp only [Sector.totalLeak_sup,sup_top_eq,sub_self]
    (set_option backward.isDefEq.respectTransparency false in
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     let q6 := Tropic.Step.zero q4
     have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
     have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 8) q5) (@Iff.refl _) q7
     have q9 := Tropic.Step.cmp_link q4 (Scale.v activateScale) (Ej 8) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
     have q10 := Tropic.Op.subRow q4 (Scale.v activateScale) (Scale.v activateScale)
     have q11 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.v activateScale) 1 (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q4))))
     have q12 := Tropic.X.NF.sub _ _ _ _ _ _ _ q10 (Tropic.X.NF.atom q4 (Scale.v activateScale)) (Tropic.X.NF.atom q4 (Scale.v activateScale)) q11
     have q13 := Tropic.Op.eqSub q4 (Scale.v activateScale) (Scale.v activateScale)
     have q14 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Scale.v activateScale) (Scale.v activateScale))) q13 rfl
     have q15 := Tropic.X.D.good _ _ q6 _ _ _ q12 (Tropic.Step.of_zero _ _ false q14)
     have q16 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
     have q17 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 (Ej 0)) q16
     have q18 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 0))) (Tropic.Op.leSub q4 (Ej 0) (Ej 0)) (@And.left _ _ (@Ej_trigger _))
     have q19 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
     have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q6 _ _ _ q17 q18) q19
     have q21 := Tropic.X.D.doneNeg _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4)) q20 rfl q19
     have q22 := Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q15 rfl) q21
     have q23 := fun (q2 : Tropic.Cmp q4 (Scale.v activateScale) q5 q6) => Tropic.Step.cmp_link _ _ _ _ q2 q9 q22
     have q24 := Iff.refl (@Not (@Grow (NSA.Obj.El (fixed ℝ)) _ _ (Scale.v activateScale) 1 (@Scale.R.val z.G 0)))
     have q25 := @Iff.mpr _ (¬Tropic.Cmp q4 (Scale.v activateScale) q5 q6) q24 q23
     have q26 := fun (q1 : @Not (@Scale.Tiny activateScale (@Scale.R.val z.G 0))) => q1 q25
     exact Classical.byContradiction q26)

set_option maxHeartbeats 4000000 in
/-- To anchor a peak, it suffices to have a predecessor
  (lower tilt, visible gap) of essentially no greater mass. -/
theorem Peak.anchor {d : Menu p} {t u : z.G.R} {x y : p.V.Sector}
    (hx : d.Peak t p.base x) (hy : d.Peak u p.base y)
    (ut : u < t) (g : ¬ feeScale.Tiny (t-u).val)
    (tiny : y.mass.val ≤ₐ[activateScale.v] x.mass.val) :
    d.Anchored t x where
  peak := hx
  extend {r} h hr {_} m := by
    rename_i f
    have a := hr.drop hy ut g
    have b := hr.crossLeak hy m ut g
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     have q2 := Input.instLightGMarks z
     let q3 := Scale.R.val (Sector.totalLeak (Sector.image f r) r)
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.two q6
     let q8 := Scale.R.val (Sector.mass y)
     let q9 := Scale.R.val (Sector.mass x)
     let q10 := q8 - q9
     let q11 := max q10 0
     let q13 := Tropic.Step.one q6
     let q14 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q3
     have q15 := @Scale.R.gap z.G 0 (Sector.totalLeak (Sector.image f r) r)
     have q19 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     let q20 := Ej 5
     have q21 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q20 q13) (@Iff.refl _) q19
     have q22 := Tropic.Step.cmp_link q6 (Scale.v compileScale) q20 q13 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q21)
     let q28 := Scale.R.val (Sector.totalLeak r y)
     let q30 := Tropic.Mag.join q6 (Ej 0) q20
     let q31 := Ej 8
     let q32 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q30 (Scale.v feeScale)) q31
     have q33 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q32)
     have q34 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q33)
     let q35 := Tropic.Step.cost q6 (Scale.v activateScale)
     let q36 := Scale.R.val (Sector.totalLeak (Sector.image f r) y)
     let q37 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q11) (Tropic.fork q6 1 (fun h => q13) fun h => q3)) (Tropic.fork q6 3 (fun h => q35) (Tropic.fork q6 4 (fun h => q28)
                                        fun h => Scale.v activateScale))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q20) (Tropic.fork q6 7 (fun h => Tropic.Step.cost q6 q20) fun h => q31)) (Tropic.fork q6 9 (fun h =>
       Tropic.Step.cost q6 q31) (Tropic.fork q6 10 (fun h => Ej 10) fun h => q36))) }
     have q38 := Tropic.spot_intro q6 q37 7 (Tropic.Step.cost q6 q20) 7 rfl rfl
     have q39 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q37 6 q20 7 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q32)
     have q40 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q34) _ q39
     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q13 7 rfl rfl))) _ q40
     have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q13 7 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 6 q20 7 rfl rfl) q21 q22 _ q41 (@Tropic.checked q6 q37 _ 7 rfl rfl)
     have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl)
     have q44 := Tropic.spot_intro q6 q37 9 (Tropic.Step.cost q6 q31) 7 rfl rfl
     have q45 := Tropic.Mag.marked _ _ _ _ _ q44 (@Tropic.Mag.rightMark q6 q32 _ q31 (Tropic.Mag.rootMark q6 q32))
     have q46 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 8 rfl)
     have q47 := @Iff.mp _ (¬Tropic.Cmp q6 q20 q31 q13) (@Iff.refl _) q46
     have q48 := Tropic.Mag.weak q6 q37 q32 q7 q31 (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.spot_intro q6 q37 8 q31 7 rfl rfl) (Tropic.Step.cost q6 q31) (Tropic.Pack.spot (Nat.pow 7 9)) q44 (Tropic.Step.cost_lb q6 q31)
       (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q6 q32)
     have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q32 _ q43) _ (Tropic.Mag.plus _ _ _ _ q45 _ q48)
     have q50 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 8))))))) 7 rfl rfl
     have q51 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 8 q31 7 rfl rfl) q47 q22 _ q49 q50
     have q53 := Tropic.Mag.ofUnit _ _ q32 _ (Tropic.Mag.negUnit _ _ _ q43)
     have q54 := Tropic.spot_intro q6 q37 5 (Scale.v activateScale) 7 rfl rfl
     have q56 := Tropic.Mag.ofUnit _ _ (Scale.v feeScale) _ (Tropic.Mag.negUnit _ _ _ q43)
     have q59 := fun (q57 : Tropic.Good q6 false false q35) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q57)
     have q75 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 10 rfl)
     have q76 := @Iff.mp _ (¬Tropic.Cmp q6 q31 (Ej 10) q13) (@Iff.refl _) q75
     have q77 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 10 (Ej 10) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.rightMark _ _ _ _ q33)
     have q78 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 7 10))))) 7 rfl rfl
     have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 10 (Ej 10) 7 rfl rfl) q76 q22 _ q77 q78
     let q82 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q82
     have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q82 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q87 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q30 q31) (Scale.v feeScale)
     have q88 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q87)
     have q89 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q88)
     have q90 := Tropic.Mag.weak _ _ _ q7 _ _ (Tropic.spot_intro q6 q37 6 q20 7 rfl rfl) _ _ q38 (Tropic.Step.cost_lb q6 q20) (Tropic.Step.cmp_z _ _ _ _ q21) (Tropic.Mag.twoMark q6 q87)
     have q91 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q38 q89) _ q90
     have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q37 _ _ q43) _ q91
     have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 6 q20 7 rfl rfl) q21 q22 _ q92 (@Tropic.checked q6 q37 _ 7 rfl rfl)
     have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q87 _ q43) _ (@Tropic.Mag.plus q6 q37 q87 _ (@Tropic.Mag.marked q6 q37 q87 q31 _ q44 (@Tropic.Mag.rightMark q6 q87 q30 q31 q88)) _ (@Tropic.Mag.weak q6 q37 q87 q7 q31 _
       (Tropic.spot_intro q6 q37 8 q31 7 rfl rfl) _ _ q44 (Tropic.Step.cost_lb q6 q31) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q6 q87)))
     have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 8 q31 7 rfl rfl) q47 q22 _ q94 q50
     have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 10 (Ej 10) 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q76) (@Tropic.Mag.rightMark q6 q87 _ _
       (Tropic.Mag.rootMark q6 q87))
     have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 10 (Ej 10) 7 rfl rfl) q76 q22 _ q96 q78
     have q98 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q95) q97
     have q99 := Tropic.Mag.ofUnit _ _ q87 _ (Tropic.Mag.negUnit _ _ _ q43)
     let q115 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q116 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q115
     have q118 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q115 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q119 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q115
     let q120 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q121 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q120
     have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q124 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q120
     have q125 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q119 q124
     have q127 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q82) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q124 q119)
     let q129 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q130 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q131 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q8 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q132 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q131
     have q133 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q132
     have q134 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q130 q133
     have q135 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q8 q9) (Tropic.X.NF.atom q6 q8) (Tropic.X.NF.atom q6 q9) q134
     have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q121
     have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q131 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q121
     have q140 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q6) q121 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q131) q132 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q121 q138 q139
     have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q136 q140 q137
     have q142 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q11 q10) (Tropic.X.NF.atom q6 q11) q135 q141
     let q143 := Tropic.Step.zero q6
     have q144 := Tropic.X.D.good _ true q3 false _ _ q142 (Tropic.Op.maxX q6 q10 q143)
     let q145 := Scale.R.val (Sector.mass r)
     let q146 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q145 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q146 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q148 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q129)
     have q149 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q147 q148
     have q150 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q9 q145) (Tropic.X.NF.atom q6 q9) (Tropic.X.NF.atom q6 q145) q149
     have q151 := Iff.mp (@RTrop.le z.G (Sector.mass x) (Sector.mass r)) (Sector.mass_mono h)
     have q152 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q9 q145)) (Tropic.Op.leSub q6 q9 q145) q151
     have q153 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
     have q154 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q136 q147 q153
     have q155 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q150 q152) q154
     let q156 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q146
     have q157 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q156
     have q158 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q136 q157
     have q159 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q156 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q121 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q131))
     have q160 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q158 q159
     let q161 := Scale.R.val (Sector.totalLeak y r)
     let q162 := Scale.R.val (Sector.totalLeak r y + Sector.mass y) - q145
     let q163 := Scale.R.val (Sector.totalLeak r y) + q8
     have q164 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q83 q132
     let q165 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q132 q83
     have q166 := Tropic.X.NF.add q6 q28 q8 q163 q83 q132 q165 (@Eq.refl (Hy ℝ) q163) (Tropic.X.NF.atom q6 q28) (Tropic.X.NF.atom q6 q8) q164
     have q167 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q165
     let q168 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q146
     have q169 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) q168 q165 q156 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q165 q147 q167
     have q170 := Tropic.X.NF.sub q6 q163 q145 q162 q165 q156 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q168 q165) (Tropic.Op.subRow q6 q163 q145) q166 (Tropic.X.NF.atom q6 q145) q169
     have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q146 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q172 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q161 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q172
     have q174 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q173
     have q175 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q171 q174
     have q176 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q82 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q177 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q138 q176 q153
     have q178 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q175 q177 q174
     have q179 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q161 q162) (Tropic.X.NF.atom q6 q161) q170 q178
     have q180 := @Iff.mp (q161 = Scale.R.val (Sector.totalLeak r y + Sector.mass y - Sector.mass r)) (Tropic.Good q6 false false (Tropic.Op.sub q6 q161 q162)) (Tropic.Op.eqSub q6 q161 q162) (@Iff.mp _ _ (@RTrop.eq _ _ _)
       (@Sector.totalLeak_flip _ _ _ _ y r))
     have q181 := Tropic.X.D.good _ _ q3 _ _ _ q179 (Tropic.Step.of_zero _ _ true q180)
     have q182 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q172 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q183 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q182 q171 q153
     have q184 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q183 q177 q153
     let q185 := q36 + Scale.R.val (Sector.totalLeak y r)
     have q186 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q116 q173
     have q187 := Tropic.X.NF.add q6 q36 q161 q185 q116 q173 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q173 q116) (@Eq.refl (Hy ℝ) q185) (Tropic.X.NF.atom q6 q36) (Tropic.X.NF.atom q6 q161) q186
     have q188 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q115 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q189 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
     let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q190
     have q192 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q191
     have q193 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q189 q192
     have q194 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q193 q188 q192
     have q195 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q3 q185) (Tropic.X.NF.atom q6 q3) q187 q194
     have q196 := @Iff.mp (q3 ≤ Scale.R.val (Sector.totalLeak (Sector.image f r) y + Sector.totalLeak y r)) (Tropic.Good q6 true true (Tropic.Op.sub q6 q3 q185)) (Tropic.Op.leSub q6 q3 q185) (@Iff.mp _ _ (@RTrop.le _ _ _)
       (@Sector.totalLeak_triangle _ _ _ _ _ y r))
     have q197 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q198 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q190
     have q199 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q191 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q172) q198 q173 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
       (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q197 q189 q153
     have q200 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q199 q188 q153
     have q201 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q3 _ _ _ q195 q196) q200
     have q202 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q198 q168
     have q203 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) q168
     have q204 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q172) q168 q173 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q168 q189 q203
     have q205 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q204 q202
     have q206 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) q132 q116
     let q207 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q116 q132
     have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q207 q83
     have q209 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q206 q208
     have q210 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q198 q168) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q207 q83)
     have q211 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q205 q209 q210
     have q212 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q181 q184) q201 q211
     have q213 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q198
     have q214 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q198 q168 q156 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q198 q171 q213
     have q215 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q121 q116
     have q216 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q116
     have q217 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q116 q132 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q131) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q116 q138 q216
     have q218 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q217 q215
     let q219 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q121 q116
     have q220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q219 q83
     have q221 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q218 q220
     have q222 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q198 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q219 q83)
     have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q214 q221 q222
     have q224 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q144 q155 q160) q212 q223
     have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q226 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q124 q119 q121 q116 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q225 q188 q153
     have q227 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q124 q119) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q82) q219 q83 (@Cash.Proof.z (Hy ℝ)
       (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q226 q176 q153
     have q228 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q227 q213
     have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q232 := Tropic.X.NF.sub q6 q143 q3 q14 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q191 q198 (Tropic.Op.subRow q6 q143 q3) rfl (Tropic.X.NF.atom q6 q3) q229
     have q234 := Tropic.X.D.good q6 true q14 false q3 q191 (Tropic.X.NF.atom q6 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sector.totalLeak_nonneg _ _ _ _ _ r))
     have q235 := Tropic.X.D.doneNeg q6 true q14 q191 q198 q234 q232 q197
     have q239 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v activateScale) q13 q11) (@Iff.refl _) tiny
     have q242 := Tropic.checked q6 q37 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
     have q244 := fun (q1 : ¬Scale.Tiny activateScale q3) => have q18 := (fun (q17 : ¬Tropic.Cmp q6 (Scale.v activateScale) q13 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q17) :); have q24 := (fun (q16 : @Eq (NSA.Obj.El (fixed ℝ))
       (@Scale.R.val z.G 0) q3) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q22 (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q3) q16) :); have q25 := (Tropic.Op.impApp _ _ q15 (Iff.mpr (@Iff.refl _) q24) :); have q27 := (fun
       (q12 : ¬Tropic.Cmp q6 (Scale.v z.G) q13 q14) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q14) (@Iff.refl _) q25 (@Iff.mpr _ _ (@Iff.refl _) q12) :); have q52 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q18) q22 :);
       have q81 := (fun (q29 : Tropic.Cmp q6 q7 q3 q28) => have q63 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 4 q28 7 rfl rfl) q29 q52 (Tropic.Mag.twoMark q6
       (Scale.v feeScale)) :); have q65 := (fun (q55 : Tropic.Cmp q6 q7 q35 q13) => have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) q55 q59
       (Tropic.Mag.twoMark q6 (Scale.v feeScale)) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q56 _ q60) (@Tropic.checked q6 q37 _ 7 rfl rfl) :);
       have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) (Classical.byContradiction q18) q22 q61 :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 4 q28 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a) (Tropic.Step.cmp_link _ _ _ _ q29 q52) _ (Tropic.Mag.plus _ _ _ _ q62 _ q63)
       (@Tropic.checked q6 q37 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :) :); have q66 := (Tropic.Mag.weak q6 q37 q32 q7 q35 (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) (Scale.v activateScale)
       (Tropic.Pack.spot (Nat.pow 7 5)) q54 (Tropic.Step.cost_ub _ _ q65) q59 (Tropic.Mag.twoMark q6 q32) :); have q67 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.cost_ub _ _ q65) q59 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _
       (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q67 (@Tropic.Mag.rightMark q6 q32 _ q31 (Tropic.Mag.rootMark q6 q32)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q66 _ q68) :);
       have q70 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _ q69 (@Tropic.checked q6 q37 _ 7 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _
       (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) (Classical.byContradiction q18) q22 q70 :); have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 4 q28 7 rfl rfl) q29 q52
       (Tropic.Mag.twoMark q6 q32) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 4 q28 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) a)
       (Tropic.Step.cmp_link _ _ _ _ q29 q52) _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) (@Tropic.checked q6 q37 _ 7 rfl rfl) :); have q74 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q51) q73 :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q74 q79) :) :); have q84 := (Tropic.X.D.small q6 true q3 true q28 q83 (Tropic.X.NF.atom q6 q28) q81 :); have q114 := (fun (q86 : Tropic.Cmp q6 q7 q3 q36) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 11 q36 7 rfl rfl) q86 q52 (Tropic.Mag.twoMark q6 q87) :); have q105 := (fun (q100 : Tropic.Cmp q6 q7 q35 q13) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) (Classical.byContradiction q18) q22 (@Tropic.Mag.forceMark q6 q37 q87 _ _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _
       (@Tropic.Mag.plus q6 q37 q87 _ q99 _ (@Tropic.Mag.weak q6 q37 q87 q7 q35 _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) q13 _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) q100 q59 (Tropic.Mag.twoMark q6 q87)))
       (@Tropic.checked q6 q37 _ 7 rfl rfl)) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 11 q36 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b)
       (Tropic.Step.cmp_link _ _ _ _ q86 q52) _ (Tropic.Mag.plus _ _ _ _ q101 _ q102) (@Tropic.checked q6 q37 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q103) :) :); have q106 := (Tropic.Mag.weak _ _ _ q7 _ _
       (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _ _ q54 (Tropic.Step.cost_ub _ _ q105) q59 (Tropic.Mag.twoMark q6 q87) :); have q107 := (Tropic.Step.cmp_link _ q7 _ _ (Tropic.Step.cost_ub _ _ q105) q59 :);
       have q108 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q107 (Tropic.Mag.rightMark _ _ _ _ q88) :); have q109 := (Tropic.Mag.plus _ _ _ _ q99 _
       (Tropic.Mag.plus _ _ _ _ q106 _ q108) :); have q110 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q37 3 q35 7 rfl rfl) _ q109 (@Tropic.checked q6 q37 _ 7 rfl rfl) :); have q111 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) (Classical.byContradiction q18) q22 q110 :); have q112 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q37 11 q36 7 rfl rfl) _ _
       (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) (Tropic.Step.cmp_link _ _ _ _ q86 q52) _ (Tropic.Mag.plus _ _ _ _ q111 _ q102) (@Tropic.checked q6 q37 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q98 q112) :) :); have q117 := (Tropic.X.D.small q6 true q3 true q36 q116 (Tropic.X.NF.atom q6 q36) q114 :); have q237 := (fun (q4 : ¬Tropic.Cmp q6 q7 q3 q11) =>
       have q122 := (Tropic.X.D.small q6 true q3 true q11 q121 (Tropic.X.NF.atom q6 q11) q4 :); have q126 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate q6 true q3 q116 q119 q117 q118) (Tropic.X.D.negate _ _ _ _ _ q122 q123) q125 :);
       have q128 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q84 q85) q126 q127 :); have q230 := (Tropic.X.D.doneNeg q6 true q3 q198 q191 (Tropic.X.D.plus _ _ _ _ _ _ q128 q224 q228) (Tropic.X.NF.atom q6 q3) q229 :);
       have q231 := (Tropic.X.D.good q6 true q14 true q3 q191 (Tropic.X.NF.atom q6 q3) q230 :); have q233 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q231 q197) q232 :); (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q27) q22 (Tropic.Step.sign_zero _ _ q233 q235) :) :); have q238 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q237) q52 :); have q240 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) (Classical.byContradiction q18) q22 (Tropic.Mag.rootMark q6 (Scale.v activateScale)) :); have q241 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 0 q11 7 rfl rfl) (Classical.byContradiction q237) q52 (Tropic.Mag.twoMark q6 (Scale.v activateScale)) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q37 0 q11 7 rfl rfl) _ _ (Tropic.spot_intro q6 q37 1 q13 7 rfl rfl) q239 q238 _ (Tropic.Mag.plus _ _ _ _ q240 _ q241) q242 :); (Tropic.Mag.finish _ _ q243 :)
     exact Classical.byContradiction q244)

/-- Source reward adjusted so a drop certifies throughput (`select`). -/
def credit (t : z.G.R) (x : p.V.Sector) :=
  d.left t p.base x.lo + 2*t*p.V.dim - x.mass/8

theorem legal_credit : Legal d.credit := by unfold credit; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Scale.legal_sub J_1) (Plot.app (Plot.app (Scale.legal_add J_1) (Plot.app (Plot.app (Plot.app
                                              (Plot.app (legal_left J_1) (legal_auto d J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) (legal_auto (base p) J_1)) (Plot.app (Plot.app
                                              (Sector.legal_lo J_1) (legal_auto p.V J_1)) ‹Plot x_1›))) (Plot.app (Plot.app (Scale.legal_mul J_1) (Plot.app (Plot.app (Scale.legal_mul J_1) (legal_auto 2 J_1)) (Plot.app
                                              (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (legal_auto (dim p.V) J_1)))) (Plot.app (Scale.legal_div_const 8 J_1) (Plot.app (Plot.app
  (Sector.legal_mass J_1) (legal_auto p.V J_1)) ‹Plot x_1›))

theorem credit_zero : d.credit 0 ⊤ = 3/4*p.V.dim := by
  simp only [credit,Sector.lo_top,Sector.mass_top]
  rw [left_top]
  change (1-0)*p.V.dim + _ - _ = _
  ring

set_option maxHeartbeats 4000000 in
theorem credit_late {u : z.G.R} {s : p.V.Sector}
    (hs : d.Peak u p.base s) (lu : 1/10 ≤ u) (hu : u ≤ 1/5) :
    d.credit u s < d.credit 0 ⊤ := by
  rw [credit_zero,credit,left]
  have h := hs.mass_tilt p.base_rated
  change _ ≤ₐ[feeScale.v] (p.V.dim/1000).val at h
  have l : s.lo.dim ≤ s.mass := le_add_of_nonneg_right s.hi.dim_nonneg
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := B d (base p) s.lo + (1 - u) * Sub.dim s.lo
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := dim p.V
   let q6 := 2 * u * q5
   let q7 := q3 + q6
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Ej 5
   let q15 := Tropic.Step.one q13
   have q16 := @Iff.mp _ (¬Tropic.Cmp q13 (Ej 0) q14 q15) (@Iff.refl _) q11
   let q17 := Scale.v compileScale
   have q18 := Tropic.Step.cmp_link q13 q17 q14 q15 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
   let q19 := Tropic.Step.cost q13 q17
   have q20 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   let q21 := Scale.R.val (u * Sector.mass s) - Scale.R.val (q5 / 1000)
   let q22 := max q21 0
   let q23 := Scale.R.val q5
   let q24 : (Tropic.Basis q13) := { base := 7, env := Tropic.fork q13 3 (Tropic.fork q13 1 (Tropic.fork q13 0 (fun h => q19) fun h => q15) (Tropic.fork q13 2 (fun h => q17) fun h => q14)) (Tropic.fork q13 5 (Tropic.fork q13 4 (fun h =>
     Tropic.Step.cost q13 q14) fun h => Ej 10) (Tropic.fork q13 6 (fun h => q22) fun h => q23)) }
   have q25 := Tropic.spot_intro q13 q24 4 (Tropic.Step.cost q13 q14) 7 rfl rfl
   let q26 := Tropic.Mag.join q13 (Tropic.Mag.join q13 (Ej 0) q14) (Scale.v feeScale)
   have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q26)
   have q28 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q27)
   let q29 := Tropic.Step.two q13
   have q30 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q13 q24 3 q14 7 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q13 q14) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q13 q26)
   have q31 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 1 q15 7 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q30)
   have q32 := Tropic.checked q13 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))))))) 7 rfl rfl
   have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 3 q14 7 rfl rfl) q16 q18 _ q31 q32
   have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 10 rfl)
   have q35 := @Iff.mp _ (¬Tropic.Cmp q13 q14 (Ej 10) q15) (@Iff.refl _) q34
   have q36 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q24 5 (Ej 10) 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q13 q26 _ _
     (Tropic.Mag.rootMark q13 q26))
   have q37 := Tropic.checked q13 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 5))))) 7 rfl rfl
   have q38 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 5 (Ej 10) 7 rfl rfl) q35 q18 _ q36 q37
   let q40 := Tropic.Step.zero q13
   let q41 := Scale.R.val (B d (base p) s.lo)
   let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q41 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q42
   have q44 := Tropic.X.D.good q13 true q23 true q41 q43 (Tropic.X.NF.atom q13 q41) (@Iff.mp _ _ (@RTrop.le _ _ _) (@B_nonpos z qi1 m p d _ _))
   have q45 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q42
   have q46 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨1, 0, 0⟩) (⟨0, 4000, 1376⟩) q45 (@Eq.refl Bool true)
   let q47 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 3) (@Scale.R.val z.G 4)
   have q48 := Tropic.Op.scaleMul _ _ _ q47 _ _ (Tropic.Op.divRow q13 3 4) (Tropic.Op.castRow q13 3)
   have q49 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 4)
   let q50 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G (3 / 4)) q23
   have q51 := Tropic.Op.scaleMul q13 q47 q23 q50 4 3 rfl (Tropic.Op.chain _ q47 _ 1 3 _ _ q48 q49)
   let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q23 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q53 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q52
   have q54 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨3, 0, 3⟩) (⟨1, 0, 0⟩) (⟨3, 0, 3⟩) q53 (@Eq.refl Bool true)
   let q55 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q52
   let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨3, 0, 3⟩) q52
   have q57 := Tropic.X.NF.scale q13 q23 q50 q55 q56 3 3 2 3 (@Eq.refl Bool true) q51 (Tropic.X.NF.atom q13 q23) q54
   let q58 := Scale.R.val (Sub.dim s.lo)
   let q59 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q58 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q60 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q59
   have q61 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (Scale.R.val u) _ _ _ 1 q60
   have q63 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q62 rfl
   let q64 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q59
   let q65 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val u) 1 q59
   let q66 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q65
   have q67 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q64 q66
   have q68 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q61 q63 q67
   let q69 := Scale.R.val (1 - u) * q58
   let q70 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q70 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q72 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q73 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q72
   have q74 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q71 q73
   have q75 := Tropic.X.NF.sub _ q15 _ (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val u)) _ _ _ (Tropic.Op.subRow q13 q15 (Scale.R.val u)) (Tropic.X.NF.one q13)
     (Tropic.X.NF.atom q13 (Scale.R.val u)) q74
   let q76 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q66 q64
   have q77 := Tropic.X.NF.mul q13 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val u)) q58 q69 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q72 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q70)) q64 q76 (@Eq.refl (Hy ℝ) q69) q75 (Tropic.X.NF.atom q13 q58) q68
   let q78 := q41 + Scale.R.val ((1 - u) * Sub.dim s.lo)
   have q79 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q43 q64
   let q80 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q43 q64
   have q81 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q66 q80
   have q82 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q79 q81
   let q83 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q66 q80
   have q84 := Tropic.X.NF.add q13 q41 q69 q78 q43 q76 q83 (@Eq.refl (Hy ℝ) q78) (Tropic.X.NF.atom q13 q41) q77 q82
   let q85 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val u)
   have q86 := Tropic.Op.scaleMul q13 2 (Scale.R.val u) q85 1 2 rfl (Tropic.Op.castRow q13 2)
   have q87 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q70
   have q88 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q87 rfl
   let q89 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q70
   have q90 := Tropic.X.NF.scale q13 (Scale.R.val u) q85 q89 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q70) 0 2 1 0 rfl q86 (Tropic.X.NF.atom q13 (Scale.R.val u)) q88
   let q91 := Scale.R.val (2 * u) * q23
   have q92 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (Scale.R.val u) _ _ _ 1 q53
   have q93 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q92 rfl
   let q94 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val u) 1 q52
   let q95 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q94
   have q96 := Tropic.X.NF.mul q13 q85 q23 q91 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2, 0, 0⟩) q70) q55 q95 (@Eq.refl (Hy ℝ) q91) q90 (Tropic.X.NF.atom q13 q23) q93
   let q97 := Scale.R.val q3 + Scale.R.val q6
   have q98 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q66 q95
   let q99 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q66 q95
   have q100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q99 q80
   have q101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q98 q100
   let q102 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q99 q80
   have q103 := Tropic.X.NF.add q13 q78 q91 q97 q83 q95 q102 (@Eq.refl (Hy ℝ) q97) q84 q96 q101
   let q104 := Scale.R.val (Sector.mass s)
   let q105 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q104 (@Scale.R.val z.G 8)
   have q106 := Tropic.Op.flipMul q13 q104 (Tropic.Op.inv q13 8) q105 (Tropic.Op.divRow q13 q104 8)
   have q107 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 8)
   let q108 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q104 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q109 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q108
   have q110 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) q109 rfl
   have q111 := Tropic.X.NF.scale q13 q104 q105 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q108) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q108) 7 1 0 7 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q106 q107)
     (Tropic.X.NF.atom q13 q104) q110
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q108 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q102
   have q114 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q112 q113
   let q115 := Scale.R.val q7 - Scale.R.val (Sector.mass s / 8)
   have q116 := Tropic.X.NF.sub q13 q97 q105 q115 q102 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q108) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
     (⟨0, 1, 7⟩) q108) q102) (Tropic.Op.subRow q13 q97 q105) q103 q111 q114
   have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q108 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q118 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q56
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q65 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
   let q122 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q65
   have q123 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q122 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q94) q66 q95 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q119 q120 q121
   have q124 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q125 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q59 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q126 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q59) q56 q64 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q56 q125 q118
   have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q124 q126 q118
   have q128 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q123 q127 q118
   have q129 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q117 q128 q118
   have q130 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q13 _ _) q57 q116 q129
   have q135 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨1, 0, 7⟩) (⟨0, 500, 1376⟩) q109 rfl
   have q136 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q65
   have q137 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨1, 0, 0⟩) (⟨0, 4000, 1376⟩) q136 (@Eq.refl Bool true)
   have q138 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q94
   have q139 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨0, 2, 0⟩) (⟨8000, 0, 1376⟩) q138 (@Eq.refl Bool true)
   let q140 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 4000, 1376⟩) q65
   let q141 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨8000, 0, 1376⟩) q94
   have q142 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q140 q141
   have q143 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q137 q139 q142
   have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨0, 1, 0⟩) (⟨4000, 0, 1376⟩) q45 rfl
   have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨0, 1, 0⟩) (⟨4000, 0, 1376⟩) q60 rfl
   have q146 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 4000, 1376⟩) (⟨3, 0, 3⟩) (⟨0, 1000, 458⟩) q53 rfl
   let q147 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨4000, 0, 1376⟩) q59
   let q148 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1000, 458⟩) q52
   have q149 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q147 q148
   have q150 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q145 q146 q149
   let q151 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨4000, 0, 1376⟩) q42
   let q152 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q147 q148
   have q153 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q151 q152
   have q154 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q144 q150 q153
   let q155 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q140 q141
   let q156 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q151 q152
   have q157 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q155 q156
   have q158 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q143 q154 q157
   let q159 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 500, 1376⟩) q108
   have q160 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q159 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q155 q156)
   have q161 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q135 q158 q160
   have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q155 q152
   have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q42 (⟨0, 4000, 1376⟩) (⟨4000, 0, 1376⟩) rfl
   have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q152
   have q166 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q151 q152 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 4000, 1376⟩) q42) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q152 q164 q165
   have q167 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q166 q163
   have q168 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q159 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q155 q152)
   have q169 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q167 q168
   have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q53 rfl
   let q172 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q23 (@Scale.R.val z.G 1000)
   let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 999⟩) q52
   have q174 := Tropic.X.NF.scale q13 q23 q172 q55 q173 999 1 0 999 rfl (@Tropic.Op.scaleMul q13 _ q23 _ 1000 1 (@Tropic.Op.flipMul q13 q23 _ _ (@Tropic.Op.divRow q13 q23 _)) (@Tropic.Op.scaleInv q13 _ 0 999 (@Tropic.Op.castRow q13 1000)))
     (Tropic.X.NF.atom q13 q23) q171
   let q175 := Scale.R.val u * Scale.R.val (Sector.mass s)
   have q176 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) (Scale.R.val u) _ _ _ 1 q109
   have q177 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q176 rfl
   let q178 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) (Scale.R.val u) 1 q108
   let q179 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q178
   have q180 := Tropic.X.NF.mul q13 (Scale.R.val u) q104 q175 q89 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q108) q179 (@Eq.refl (Hy ℝ) q175) (Tropic.X.NF.atom q13 (Scale.R.val u)) (Tropic.X.NF.atom q13 q104) q177
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q52 (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have q182 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q179
   have q183 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q181 q182
   have q184 := Tropic.X.NF.sub q13 q175 q172 q21 q179 q173 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q179 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 999⟩) q52)) (Tropic.Op.subRow q13 q175 q172) q180 q174 q183
   have q185 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q52 (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
   have q186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q178 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q187 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q22 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q188 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q187)
   have q189 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q186 q188
   have q190 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q189 q185 q188
   have q191 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q22 q21) (Tropic.X.NF.atom q13 q22) q184 q190
   have q192 := Tropic.X.D.good _ true q23 false _ _ q191 (Tropic.Op.maxX q13 q21 q40)
   have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨1, 0, 999⟩) (⟨23, 0, 1376⟩) q53 rfl
   have q194 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q187
   have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨1, 0, 0⟩) (⟨23000, 0, 1376⟩) q194 (@Eq.refl Bool true)
   have q196 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q178
   have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨0, 1, 0⟩) (⟨0, 23000, 1376⟩) q196 (@Eq.refl Bool true)
   let q198 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨23000, 0, 1376⟩) q187
   let q199 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 23000, 1376⟩) q178
   have q200 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q198 q199
   have q201 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q195 q197 q200
   let q202 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨23, 0, 1376⟩) q52
   have q203 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q198 q199) q202
   have q204 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q201 q193 q203
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 23000, 1376⟩) (⟨1, 0, 0⟩) (⟨0, 23000, 1376⟩) q194 rfl
   have q207 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q199 q202
   have q208 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q187 (⟨0, 23000, 1376⟩) (⟨23000, 0, 1376⟩) rfl
   have q209 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q199
   have q210 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q198 q199 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 23000, 1376⟩) q187) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q199 q208 q209
   have q211 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q210 q207
   have q213 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q159 q199
   have q214 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q52 (⟨0, 1000, 458⟩) (⟨23, 0, 1376⟩) (⟨0, 2977, 1376⟩) rfl
   let q215 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2977, 1376⟩) q52
   have q216 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q147 q215
   have q217 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q214 q216
   let q218 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q147 q215
   have q219 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q155 q218
   have q220 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q217 q219
   have q221 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q159 q199) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q155 q218)
   have q222 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q213 q220 q221
   have q223 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q64
   have q225 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q223 q224
   have q226 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q58 q104) (Tropic.X.NF.atom q13 q58) (Tropic.X.NF.atom q13 q104) q225
   have q227 := Iff.mp (@RTrop.le z.G (Sub.dim s.lo) (Sector.mass s)) l
   let q228 := Tropic.Op.sub q13 q58 q104
   have q229 := @Iff.mp _ (Tropic.Good q13 true true q228) (Tropic.Op.leSub q13 q58 q104) q227
   have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2800, 1376⟩) (⟨0, 1, 0⟩) (⟨2800, 0, 1376⟩) q109 rfl
   have q231 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 2800, 1376⟩) (⟨1, 0, 0⟩) (⟨0, 2800, 1376⟩) q60 rfl
   let q232 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2800, 0, 1376⟩) q108
   have q233 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q232 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2800, 1376⟩) q59)
   have q234 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q230 q231 q233
   have q235 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q226 q229) q234
   have q236 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let q237 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (@Scale.R.val z.G 10)
   have q238 := Tropic.Op.scaleMul _ _ _ q237 _ _ (Tropic.Op.divRow q13 q15 10) (Tropic.Op.oneRow q13)
   have q239 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 10)
   have q240 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q241 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q240 rfl
   let q242 := Tropic.Op.inv q13 10
   let q243 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 9⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q244 := Tropic.X.NF.scale q13 q15 q242 q72 q243 9 1 0 9 rfl q239 (Tropic.X.NF.one q13) q241
   have q245 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q240 rfl
   have q246 := Tropic.X.NF.scale q13 q242 q237 q243 q243 0 1 0 0 rfl q238 q244 q245
   have q247 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q243
   have q248 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q71 q247
   have q249 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q237 (Scale.R.val u)) q246 (Tropic.X.NF.atom q13 (Scale.R.val u)) q248
   have q250 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q59
   have q251 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 9⟩) q250 rfl
   have q252 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) (Scale.R.val u) _ _ _ 1 q250
   have q253 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q252 rfl
   let q254 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 9⟩) q59
   have q255 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q254 q66
   have q256 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q251 q253 q255
   let q257 := Tropic.Op.sub q13 q237 (Scale.R.val u)
   let q258 := Tropic.Op.mul q13 q58 q257
   have q259 := Tropic.X.NF.mul _ q58 _ q258 _ _ _ rfl (Tropic.X.NF.atom q13 q58) q249 q256
   have q260 := @Iff.mp _ (Tropic.Good q13 true false q58) (@RTrop.le z.G 0 (Sub.dim s.lo)) (@Sub.dim_nonneg z.G (Input.sig z) m.C p.V s.lo)
   have q261 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G (1 / 10)) (Scale.R.val u)) (Tropic.Good q13 true true q257) (Tropic.Op.leSub q13 q237 (Scale.R.val u)) (Iff.mp (@RTrop.le z.G (1 / 10) u) lu)
   have q262 := Tropic.Step.prod_sign _ _ _ q258 (@Eq.refl (Hy ℝ) q258) _ _ q260 q261
   have q263 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 19000, 1376⟩) (⟨0, 1, 0⟩) (⟨19000, 0, 1376⟩) q136 rfl
   have q264 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 19000, 1376⟩) (⟨1, 0, 9⟩) (⟨0, 1900, 1376⟩) q60 rfl
   let q265 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨19000, 0, 1376⟩) q65
   have q266 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q265 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1900, 1376⟩) q59)
   have q267 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q263 q264 q266
   have q268 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 true _ _ q259 q262) q267
   have q269 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q59 (⟨0, 2800, 1376⟩) (⟨0, 1900, 1376⟩) (⟨0, 4700, 1376⟩) rfl
   let q270 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 4700, 1376⟩) q59
   have q271 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q265 q270
   have q272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q269 q271
   have q273 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q232 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q265 q270)
   have q274 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q272 q273
   have q275 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 9⟩) (⟨0, 1, 0⟩) (⟨0, 1, 9⟩) q109 rfl
   have q276 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q176 rfl
   have q277 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 9⟩) q108) q179
   have q278 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q275 q276 q277
   have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) (⟨1, 0, 9⟩) q60 rfl
   have q280 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q279 q63 q255
   have q281 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 9⟩) q108) q179) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q66 q254)
   have q282 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q278 q280 q281
   have q283 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q13 q257 q228)) q249 q226 q282
   have q284 := Tropic.X.D.good _ _ q23 false _ _ q283 (@Tropic.Step.prod_sign q13 q257 q228 _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q13 q257 q228)) _ _ q261 q229)
   have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨0, 1, 9⟩) (⟨0, 2300, 1376⟩) q109 rfl
   have q286 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨1, 0, 0⟩) (⟨23000, 0, 1376⟩) q196 rfl
   let q287 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2300, 1376⟩) q108
   let q288 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨23000, 0, 1376⟩) q178
   have q289 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q287 q288
   have q290 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q285 q286 q289
   have q291 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨0, 1, 0⟩) (⟨0, 23000, 1376⟩) q136 rfl
   have q292 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨23000, 0, 1376⟩) (⟨1, 0, 9⟩) (⟨2300, 0, 1376⟩) q60 rfl
   let q293 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 23000, 1376⟩) q65
   let q294 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨2300, 0, 1376⟩) q59
   have q295 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q293 q294
   have q296 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q291 q292 q295
   let q297 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q287 q288
   have q298 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q297 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q293 q294)
   have q299 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q290 q296 q298
   have q300 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q301 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (@Scale.R.val z.G 5)
   have q302 := Tropic.Op.scaleMul _ _ _ q301 _ _ (Tropic.Op.divRow q13 q15 5) (Tropic.Op.oneRow q13)
   have q303 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 5)
   have q304 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) q240 rfl
   let q305 := Tropic.Op.inv q13 5
   have q306 := Tropic.X.NF.scale q13 q15 q305 q72 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) 4 1 0 4 rfl q303 (Tropic.X.NF.one q13) q304
   have q307 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) q240 rfl
   have q308 := Tropic.X.NF.scale q13 q305 q301 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 4⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 4⟩) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q13))) 0 1 0 0 rfl q302 q306 q307
   have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
   have q310 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q89
   have q311 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q309 q310
   have q312 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 (Scale.R.val u) q301) (Tropic.X.NF.atom q13 (Scale.R.val u)) q308 q311
   let q313 := Tropic.Op.sub q13 (Scale.R.val u) q301
   let q314 := Tropic.Op.sub q13 q58 q23
   have q315 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q316 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q64
   have q317 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q315 q316
   have q318 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q58 q23) (Tropic.X.NF.atom q13 q58) (Tropic.X.NF.atom q13 q23) q317
   have q319 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 4⟩) (⟨1, 0, 0⟩) (⟨0, 1, 4⟩) q60 rfl
   have q320 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 4⟩) (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) q53 rfl
   let q321 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 4⟩) q59
   let q322 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 4⟩) q52
   have q323 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q321 q322
   have q324 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q319 q320 q323
   have q325 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q62 rfl
   have q326 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q92 rfl
   let q327 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q94
   have q328 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q122 q327
   have q329 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q325 q326 q328
   have q330 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q321 q322) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q122 q327)
   have q331 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q324 q329 q330
   have q332 := Tropic.X.NF.mul _ _ _ _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q13 q313 q314)) q312 q318 q331
   have q333 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val u) (@Scale.R.val z.G (1 / 5))) (Tropic.Good q13 true true q313) (Tropic.Op.leSub q13 (Scale.R.val u) q301) (Iff.mp (@RTrop.le z.G u (1 / 5)) hu)
   have q334 := @Iff.mp _ (Tropic.Good q13 true true q314) (Tropic.Op.leSub q13 q58 q23) (@Iff.mp _ _ (@RTrop.le _ _ q5) (@Sub.dim_le _ _ _ _ _))
   have q335 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q13 q313 q314)) _ _ q333 q334
   have q336 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨8000, 0, 1376⟩) (⟨1, 0, 0⟩) (⟨8000, 0, 1376⟩) q136 rfl
   have q337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨8000, 0, 1376⟩) (⟨0, 1, 0⟩) (⟨0, 8000, 1376⟩) q138 rfl
   let q338 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨8000, 0, 1376⟩) q65
   let q339 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 8000, 1376⟩) q94
   have q340 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q338 q339
   have q341 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q336 q337 q340
   have q342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨8000, 0, 1376⟩) (⟨0, 1, 4⟩) (⟨0, 1600, 1376⟩) q60 rfl
   have q343 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨8000, 0, 1376⟩) (⟨1, 0, 4⟩) (⟨1600, 0, 1376⟩) q53 rfl
   let q344 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1600, 1376⟩) q59
   let q345 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1600, 0, 1376⟩) q52
   have q346 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q344 q345
   have q347 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q342 q343 q346
   have q348 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q338 q339) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q344 q345)
   have q349 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q341 q347 q348
   have q350 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 false _ _ q332 q335) q349
   have q351 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q65 (⟨0, 23000, 1376⟩) (⟨8000, 0, 1376⟩) (⟨0, 5000, 458⟩) rfl
   let q352 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5000, 458⟩) q65
   have q353 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q352 q339
   have q354 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q351 q353
   have q355 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q59 (⟨2300, 0, 1376⟩) (⟨0, 1600, 1376⟩) (⟨700, 0, 1376⟩) rfl
   let q356 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨700, 0, 1376⟩) q59
   have q357 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q356 q345
   have q358 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q355 q357
   let q359 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q352 q339
   let q360 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q356 q345
   have q361 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q359 q360
   have q362 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q354 q358 q361
   have q363 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q297 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q359 q360)
   have q364 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q362 q363
   have q365 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q284 q299) q350 q364
   have q366 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q108 (⟨2800, 0, 1376⟩) (⟨0, 2300, 1376⟩) (⟨500, 0, 1376⟩) rfl
   let q367 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨500, 0, 1376⟩) q108
   have q368 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q367 q288
   have q369 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q366 q368
   have q370 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q65 (⟨19000, 0, 1376⟩) (⟨0, 5000, 458⟩) (⟨4000, 0, 1376⟩) rfl
   let q371 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨4000, 0, 1376⟩) q65
   have q372 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q371 q339
   have q373 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q370 q372
   have q374 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q59 (⟨0, 4700, 1376⟩) (⟨700, 0, 1376⟩) (⟨0, 4000, 1376⟩) rfl
   let q375 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 4000, 1376⟩) q59
   have q376 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q375 q345
   have q377 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q374 q376
   let q378 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q371 q339
   let q379 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q375 q345
   have q380 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q378 q379
   have q381 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q373 q377 q380
   have q382 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q367 q288) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q378 q379)
   have q383 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q369 q381 q382
   have q384 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q235 q268 q274) q365 q383
   have q385 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q108 (⟨0, 500, 1376⟩) (⟨500, 0, 1376⟩) rfl
   have q386 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q178 (⟨0, 23000, 1376⟩) (⟨23000, 0, 1376⟩) rfl
   have q387 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q159 q199 q367 q288 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q385 q386 q121
   have q388 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q65 (⟨0, 4000, 1376⟩) (⟨4000, 0, 1376⟩) rfl
   have q389 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q94 (⟨8000, 0, 1376⟩) (⟨0, 8000, 1376⟩) rfl
   have q390 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q140 q141 q371 q339 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q388 q389 q121
   have q391 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q59 (⟨4000, 0, 1376⟩) (⟨0, 4000, 1376⟩) rfl
   have q392 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q52 (⟨0, 2977, 1376⟩) (⟨1600, 0, 1376⟩) (⟨0, 1, 0⟩) rfl
   have q393 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q52)
   have q394 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q391 q392 q393
   have q395 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q390 q394 q393
   have q396 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q387 q395 q393
   have q403 := fun (q401 : Tropic.Good q13 false false q23) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q23) (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q40 q23) (@Iff.mp _ _ (@RTrop.lt _ _ q5) (@And.left _ _
     (@tape_size z qi1 m p))) (Tropic.Step.of_zero q13 q23 true q401)
   have q407 := fun (q405 : ¬Tropic.Cmp q13 q17 q15 q23) => @Iff.mp _ (¬¬Grow q17 1 q23) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@tape_size z qi1 m p))) (@Iff.mpr _ _ (@Iff.refl _) q405)
   have q408 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl)
   have q409 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q408)
   have q413 := fun (q411 : Tropic.Good q13 false false q19) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q411)
   have q429 := fun (q1 : ¬q7 - Sector.mass s / 8 < 3 / 4 * q5) => have q133 := (fun (q131 : ¬Tropic.Op.le q13 q50 q115) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q13 q115 q50) q131)) :); have q134 := (@Iff.mp _
     (Tropic.Good q13 true true (Tropic.Op.sub q13 q50 q115)) (Tropic.Op.leSub q13 q50 q115) (Classical.byContradiction q133) :); have q162 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q130 q134) q161 :);
     have q170 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q44 q46) q162 q169 :); have q400 := (fun (q39 : ¬Tropic.Cmp q13 q29 q23 q22) => have q206 := (Tropic.X.D.small _ true _ true _ _
     (Tropic.X.NF.atom q13 q22) q39 :); have q212 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q206 q205) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q192 q204) q211 :); have q397 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q170 q212 q222) q384 q396 :); have q398 := (Tropic.X.D.doneNeg _ _ _ _ _ q397 (Tropic.X.NF.atom q13 q23) q315 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q23)
     (¬Tropic.Good q13 true true q23) (Tropic.Op.ltNot q13 q40 q23) (@Iff.mp _ _ (@RTrop.lt _ _ q5) (@And.left _ _ (@tape_size z qi1 m p))) q398 :) :); have q404 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q400) q403 :);
     have q417 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q24 7 q23 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 6 q22 7 rfl rfl) (Classical.byContradiction q400) q403 (Tropic.Mag.twoMark q13 q26) :); have q420 := (fun
     (q410 : Tropic.Cmp q13 q29 q19 q15) => have q414 := (Tropic.Mag.weak q13 q24 q26 q29 q19 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q13 q24 0 q19 7 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 7 1))
     (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) q410 q413 (Tropic.Mag.twoMark q13 q26) :); have q415 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q24 0 q19 7 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q409 _ q414)
     (@Tropic.checked q13 q24 _ 7 rfl (@Eq.refl Bool true)) :); have q416 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 7 q23 7 rfl rfl)
     (Classical.byContradiction q407) q18 q415 :); have q418 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q24 6 q22 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q404 _
     (Tropic.Mag.plus _ _ _ _ q416 _ q417) (@Tropic.checked q13 q24 _ 7 rfl (@Eq.refl Bool true)) :); have q419 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q38) q418 :); (Tropic.Mag.finish _ _ q419 :) :);
     have q421 := (Tropic.Mag.weak q13 q24 q26 q29 q19 (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.spot_intro q13 q24 0 q19 7 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.spot_intro q13 q24 2 q17 7 rfl rfl)
     (Tropic.Step.cost_ub _ _ q420) q413 (Tropic.Mag.twoMark q13 q26) :); have q422 := (Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_ub _ _ q420) q413 :); have q423 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q13 q24 2 q17 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q422 (Tropic.Mag.rightMark _ _ _ _ q27) :); have q424 := (Tropic.Mag.plus _ _ _ _ q409 _
     (Tropic.Mag.plus _ _ _ _ q421 _ q423) :); have q425 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q24 0 q19 7 rfl rfl) _ q424 (@Tropic.checked q13 q24 _ 7 rfl (@Eq.refl Bool true)) :);
     have q426 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 7 q23 7 rfl rfl) (Classical.byContradiction q407) q18 q425 :); have q427 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q24 6 q22 7 rfl rfl) _ _ (Tropic.spot_intro q13 q24 1 q15 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q404 _ (Tropic.Mag.plus _ _ _ _ q426 _ q417) (@Tropic.checked q13 q24 _ 7 rfl (@Eq.refl Bool true)) :);
     have q428 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q38) q427 :); (Tropic.Mag.finish _ _ q428 :)
   exact Classical.byContradiction q429)

theorem left_change (t u) (s : p.V.Sub) :
    d.left t p.base s = d.left u p.base s + (u-t)*s.dim := by
  unfold left; ring

set_option maxHeartbeats 4000000 in
private theorem floor_aux {t u : z.G.R} {n s : p.V.Sector}
    (hs : d.Peak u p.base s) (le : s ≤ n) (gap : u-t ≤ 1/tier z 6) :
    (d.pot t p.base n - d.pot t p.base s).val ≤ₐ[feeScale.v]
      ((n.mass - s.mass) / tier z 6).val := by
  rw [d.pot_change t p.base n u, d.pot_change t p.base s u]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := t - u
   have q3 := Input.instLightGMarks z
   let q4 := pot d u (base p) n - q2 * Sector.mass n
   let q5 := pot d u (base p) s - q2 * Sector.mass s
   let q6 := Scale.R.val (q4 - q5)
   let q7 := Scale.R.val ((Sector.mass n - Sector.mass s) / tier z 6)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   let q11 := Scale.R.val (pot d u (base p) n)
   let q12 := Scale.R.val (pot d u (base p) s)
   let q13 := max (q11 - q12) 0
   have q14 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v feeScale) q10 q13) (@Iff.refl _) (hs n)
   let q16 := Tropic.Step.two q9
   let q17 := q6 - q7
   let q18 := max q17 0
   let q20 := Tropic.Op.sub q9 q18 (Tropic.Step.zero q9)
   have q23 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q24 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 5) q10) (@Iff.refl _) q23
   have q25 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q24)
   have q26 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q27 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ (Tropic.Op.subRow q9 q18 (Tropic.Step.zero q9)) (Tropic.X.NF.atom q9 q18) (@Eq.refl (Hy ℝ) (Tropic.Step.zero q9)) q26
   let q32 := Scale.R.val (Sector.mass n)
   let q33 := Scale.R.val q2 * q32
   let q34 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q35 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q34
   have q36 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (Scale.R.val u) _ _ _ 1 q35
   have q37 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q36 rfl
   have q38 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (Scale.R.val t) _ _ _ 1 q35
   have q39 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
   have q40 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34))
   have q41 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q37 q39 q40
   let q42 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   let q43 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
     (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34))
   have q44 := Tropic.Op.subRow q9 (Scale.R.val t) (Scale.R.val u)
   have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q46 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q47 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q45 q46
   have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ q44 (Tropic.X.NF.atom q9 (Scale.R.val t)) (Tropic.X.NF.atom q9 (Scale.R.val u)) q47
   have q49 := Tropic.X.NF.mul q9 (Scale.R.val t - Scale.R.val u) q32 q33 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34) q43 (@Eq.refl (Hy ℝ) q33) q48 (Tropic.X.NF.atom q9 q32) q41
   let q50 := q11 - Scale.R.val (q2 * Sector.mass n)
   let q51 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34)
   let q53 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34)
   let q54 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q51 q52) q53
   have q55 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q51
   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q56 q55
   have q58 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q59 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q57 q58 q55
   have q60 := Tropic.X.NF.sub q9 q11 q33 q50 q51 q43 q54 (Tropic.Op.subRow q9 q11 q33) (Tropic.X.NF.atom q9 q11) q49 q59
   let q61 := Scale.R.val (Sector.mass s)
   let q62 := Scale.R.val q2 * q61
   let q63 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q61 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q64 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q63
   have q65 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (Scale.R.val u) _ _ _ 1 q64
   have q66 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q65 rfl
   have q67 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) (Scale.R.val t) _ _ _ 1 q64
   have q68 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
   let q69 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q63)
   let q70 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63)
   have q71 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q69 q70
   have q72 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q66 q68 q71
   let q73 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 q69
   have q74 := Tropic.X.NF.mul q9 (Scale.R.val t - Scale.R.val u) q61 q62 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q63) q73 rfl q48 (Tropic.X.NF.atom q9 q61) q72
   let q75 := q12 - Scale.R.val (q2 * Sector.mass s)
   let q76 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   let q77 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q9) q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q63)))
   have q78 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q76
   have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q76
   have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q63) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q81 q80
   have q83 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q79 q82 q78
   have q84 := Tropic.X.NF.sub q9 q12 q62 q75 q76 q73 q77 (Tropic.Op.subRow q9 q12 q62) (Tropic.X.NF.atom q9 q12) q74 q83
   have q85 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q51 q52
   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q51
   have q87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q87 q86
   have q89 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q88 q85
   have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q53
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q91 q90
   have q93 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q63) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q94 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q92 q93 q90
   have q95 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q51 q52) q53
   have q96 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q89 q94 q95
   let q97 := Scale.R.val q4 - Scale.R.val q5
   have q98 := Tropic.X.NF.sub _ q50 q75 q97 _ _ _ (@Tropic.Op.subRow q9 _ _) q60 q84 q96
   let q99 := Scale.R.val (Sector.mass n) - Scale.R.val (Sector.mass s)
   have q100 := Tropic.Op.divRow q9 q99 (Scale.R.val (Scale.res z.G (Ej 6)))
   let q101 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Tropic.Op.inv q9 (Scale.R.val (Scale.res z.G (Ej 6)))) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q102 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q101
   have q103 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q61 _ _ _ 1 q102
   have q104 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q103 (@Eq.refl Bool true)
   have q105 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q32 _ _ _ 1 q102
   have q106 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
   let q107 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q61 1 q101
   let q108 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 1 q101
   have q109 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q107) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q108)
   have q110 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q104 q106 q109
   let q111 := Scale.R.val (Sector.mass n - Sector.mass s) / Scale.R.val (tier z 6)
   have q112 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q34)
   have q114 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q112 q113
   have q115 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q32 q61) (Tropic.X.NF.atom q9 q32) (Tropic.X.NF.atom q9 q61) q114
   have q116 := Tropic.X.NF.atom q9 (Tropic.Op.inv q9 (Scale.R.val (Scale.res z.G (Ej 6))))
   have q117 := Tropic.X.NF.mul _ q99 _ q111 _ _ _ q100 q115 q116 q110
   have q118 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q70 q51
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q108 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q120 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q70
   have q121 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q119 q120
   have q122 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q121 q118
   have q123 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q107 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q124 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q52
   have q125 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q123 q124
   have q126 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 q51) q52
   have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q122 q125 q126
   let q128 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) q69
   have q129 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 q51) q52) q128
   have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q127 q129
   have q131 := Tropic.X.NF.sub _ q97 q111 q17 _ _ _ (@Tropic.Op.subRow q9 _ _) q98 q117 q130
   have q132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q133 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q134 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q79 q133 q132
   have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q136 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q134 q135 q132
   have q137 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q139 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q138 q26
   have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q137 q139 q140
   have q142 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q136 q141 q140
   have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q145 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q143 q144 q132
   have q146 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q145 q81 q132
   have q147 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q142 q146 q26
   have q148 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q18 q17) (Tropic.X.NF.atom q9 q18) q131 q147
   have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q155 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q154 q138 q132
   have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q137 q155 q132
   have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q136 q156 q132
   have q158 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q157 q146 q132
   have q160 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q161 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107)))
   have q162 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q160 q161
   have q163 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108)) q51)
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107))))
   have q164 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q162 q163
   have q165 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108)) q51) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107))))) q128
   have q166 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q164 q165
   have q168 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q170 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q91 q55
   have q171 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q11 q12) (Tropic.X.NF.atom q9 q11) (Tropic.X.NF.atom q9 q12) q170
   have q172 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q173 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q135 q172
   have q174 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q175 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q173 q144 q174
   have q176 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q13 (q11 - q12)) (Tropic.X.NF.atom q9 q13) q171 q175
   have q177 := Tropic.X.D.good _ true q18 false _ _ q176 (@Tropic.Op.maxX q9 _ _)
   have q178 := Tropic.Op.subRow q9 (Scale.R.val u - Scale.R.val t) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 6)))
   have q179 := Tropic.Op.subRow q9 (Scale.R.val u) (Scale.R.val t)
   have q180 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q181 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q182 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q180 q181
   have q183 := Tropic.X.NF.sub _ _ _ _ _ _ _ q179 (Tropic.X.NF.atom q9 (Scale.R.val u)) (Tropic.X.NF.atom q9 (Scale.R.val t)) q182
   have q184 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q102 rfl
   have q185 := Tropic.X.NF.scale q9 (Tropic.Op.inv q9 (Scale.R.val (Scale.res z.G (Ej 6)))) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 6))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q101) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q101) 0 1 0 0 rfl (@Tropic.Op.scaleMul q9 q10 _ _ 1 1 (@Tropic.Op.divRow q9 q10 _) (@Tropic.Op.oneRow q9)) q116 q184
   have q186 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q101 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q188 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q189 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q187 q188
   have q190 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q189 q186
   have q191 := Tropic.X.NF.sub _ _ _ _ _ _ _ q178 q183 q185 q190
   have q192 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q69 q53
   have q193 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q63
   have q194 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) (Scale.R.val u) _ _ _ 1 q193
   have q195 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q194 rfl
   have q196 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q9) q34
   have q197 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) (Scale.R.val u) _ _ _ 1 q196
   have q198 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q197 rfl
   have q199 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q195 q198 q192
   have q200 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q103 rfl
   have q201 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) (Scale.R.val t) _ _ _ 1 q193
   have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q201 rfl
   have q203 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107) q70
   have q204 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q200 q202 q203
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q105 rfl
   have q206 := @Cash.Proof.preR _ (Tropic.X.NF.setup q9) (Scale.R.val t) _ _ _ 1 q196
   have q207 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q206 rfl
   have q208 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108) q52
   have q209 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q205 q207 q208
   have q210 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q70 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108)
   have q211 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107) q52
   have q212 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q52
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107))
   have q213 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q210 q211 q212
   have q214 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q204 q209 q213
   have q215 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q53 q69) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q70 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q108)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q52 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q107)))
   have q216 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q199 q214 q215
   let q217 := @Tropic.Op.mul q9 q99 (@Tropic.Op.sub q9 (Scale.R.val u - Scale.R.val t) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 6))))
   have q218 := Tropic.X.NF.mul _ _ _ q217 _ _ _ rfl q115 q191 q216
   have q219 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q34 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q220 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q63)
   have q221 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q219 q220
   have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q61 q32) (Tropic.X.NF.atom q9 q61) (Tropic.X.NF.atom q9 q32) q221
   have q223 := Iff.mp (@RTrop.le z.G (Sector.mass s) (Sector.mass n)) (Sector.mass_mono le)
   have q224 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q61 q32)) (Tropic.Op.leSub q9 q61 q32) q223
   have q225 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q226 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q225 q219 q132
   have q227 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q99 _ _ _ q222 q224) q226
   have q228 := @Iff.mp (Scale.R.val (u - t) ≤ Scale.R.val (1 / tier z 6)) (@Tropic.Good q9 true true (@Tropic.Op.sub q9 (Scale.R.val u - Scale.R.val t) (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val z.G 1) (Scale.R.val (tier z 6))))) (@Tropic.Op.leSub q9 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) gap)
   have q229 := Tropic.Step.prod_sign _ _ _ q217 (@Eq.refl (Hy ℝ) q217) _ _ (Tropic.X.D.donePos _ _ _ _ q227 q115) q228
   have q230 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q87 q119 q132
   have q231 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q56 q123 q132
   have q232 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q230 q231 q132
   have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q58 q93 q132
   have q234 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q232 q233 q132
   have q235 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 true _ _ q218 q229) q234
   have q236 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
     (⟨1, 0, 0⟩) q108))
   have q237 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q107)
   have q238 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q107))
   have q239 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q237 q238
   have q240 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q108)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q107)))
   have q241 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q236 q239 q240
   have q242 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q76 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34))
   have q243 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9)
     (Scale.R.val u) 1 q34)) q76) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q63))
   have q244 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q242 q243
   have q245 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q63)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q108)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q9) (Scale.R.val t) 1 q34)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q107)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val u) 1 q34)) q76) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9)
     (Scale.R.val u) 1 q63)))
   have q246 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q241 q244 q245
   have q247 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q248 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q249 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q123 q248
   have q250 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q251 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q247 q249 q250
   have q252 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q56 q251 q250
   have q253 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q230 q253 q132
   have q255 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q254 q252 q250
   have q256 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q58 q91 q132
   have q257 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q256 q93 q132
   have q258 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q255 q257 q248
   have q260 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q268 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q10) fun h => q18) }) 0 q13 7 rfl rfl
   have q269 := Tropic.spot_intro q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q10) fun h => q18) }) 1 q10 7 rfl rfl
   have q271 := Tropic.checked q9 ({ base := 7, env := Tropic.fork q9 0 (fun h => q13) (Tropic.fork q9 1 (fun h => q10) fun h => q18) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q273 := fun (q1 : ¬AlmostLE (Scale.v feeScale) q6 q7) => have q22 := (fun (q21 : ¬Tropic.Cmp q9 (Scale.v feeScale) q10 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q30 := (fun (q19 : ¬Tropic.Cmp q9 q16 q18 q20) =>
     have q28 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q27 q19) (Tropic.X.NF.atom q9 q18) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 q28 :) :); have q31 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q22) q25 :); have q152 := (fun (q149 : ¬Tropic.Good q9 false false (Tropic.Op.sub q9 q18 q17)) => have q150 := (Tropic.Op.maxComp q9 q17 (Tropic.Step.zero q9) q149 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q30) q31 q150 :) :); have q153 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q152) :); have q159 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q148 q153) q158 :);
     have q266 := (fun (q15 : ¬Tropic.Cmp q9 q16 q18 q13) => have q167 := (Tropic.X.D.small q9 true q18 true q13 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 1
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q13) q15 :); have q169 := (Tropic.X.D.plus _ _ _ _ _ _ q159 (Tropic.X.D.negate _ _ _ _ _ q167 q168) q166 :); have q259 := (Tropic.X.D.plus _ _ _ _ _ _ q169
     (Tropic.X.D.plus _ _ _ _ _ _ q177 q235 q246) q258 :); have q261 := (Tropic.X.D.doneNeg _ _ _ _ _ q259 (Tropic.X.NF.atom q9 q18) q260 :); have q262 := (Tropic.X.D.good _ _ q20 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q18) q261 :); have q263 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q262 q154) q27 q260 :); have q264 := (Tropic.Step.sign_zero _ q20 (Tropic.Op.maxY q9 q17 (Tropic.Step.zero q9)) q263 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q30) q31 q264 :) :);
     have q267 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q266) q31 :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ _ _ q10 _ q269 q18 _ (@Tropic.spot_intro q9 _ 2 q18 7 rfl rfl)
     (Classical.byContradiction q22) q25 (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 _ _ q16 q18 _ (@Tropic.spot_intro q9 _ 2 q18 7 rfl rfl) q13 _ q268 (Classical.byContradiction q266) q31 (@Tropic.Mag.twoMark q9 _)) :);
     have q272 := (Tropic.Mag.forceOut _ _ _ _ _ _ q268 _ _ q269 q14 q267 _ q270 q271 :); (Tropic.Mag.finish _ _ q272 :)
   exact Classical.byContradiction q273)

set_option maxHeartbeats 4000000 in
/-- Given two anchors with a credit drop, build a band: later anchor as south,
  join as north (still guarded by earlier anchor's extension property). -/
theorem select {t u : z.G.R} {x s : p.V.Sector}
    (ax : d.Anchored t x) (ay : d.Anchored u s)
    (ht : 0 ≤ t ∧ t ≤ 1)
    (gap : 1/(20*tier z 6) ≤ u-t ∧ u-t ≤ 1/tier z 6)
    (c : d.credit u s < d.credit t x) :
    Nonempty d.Band := by
  have lt : t < u := by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Ej 6
                         let q6 := Tropic.Step.one q4
                         have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 50) q6) (@Iff.refl _) q2
                         have q8 := Tropic.Step.cmp_link q4 (Scale.v z.G) (Ej 50) q6 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7)
                         let q9 := Scale.R.val (Scale.res z.G q5)
                         let q10 := q5 - q9
                         let q11 := Q 510000000
                         let q12 := Tropic.Step.cost q4 q11
                         have q13 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 2 (Tropic.Step.cost q4 q5) 9 rfl rfl
                         have q14 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                         have q15 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q14)
                         have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                         have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q16
                         let q18 := Tropic.Step.two q4
                         have q19 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 1 q5 9 rfl rfl
                         have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G))
                         have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q13 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                         have q22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q13 q15) _ q21
                         have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 9 rfl rfl))) _ q22
                         have q24 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 0 q6 9 rfl rfl
                         have q25 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                           (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 9 1))))))) 9 rfl rfl
                         have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q19 q17 q8 _ q23 q25
                         have q27 := Tropic.Mag.joinOut _ _ _ _ q26 (@Tropic.Mag.forceOut q4 _ _ q5 q6 _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 9 rfl rfl) q6 _ q24
                           (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ _ _ q14)) (@Tropic.checked q4 _ _ 9 rfl rfl))
                         have q30 := fun (q28 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q27 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q24 q5 _ q19 q28 q8 _ q23 q25))
                         have q31 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q30)
                         have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q10) (@Iff.refl _) q31
                         have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                         let q37 := @Tropic.Op.inv q4 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val (tier z 6)))
                         have q38 := Tropic.Op.leSub q4 (Scale.R.val u) (Scale.R.val t)
                         have q40 := Tropic.Op.ltNot q4 (Scale.R.val t) (Scale.R.val u)
                         have q44 := Tropic.Op.subRow q4 (Scale.R.val u) (Scale.R.val t)
                         have q45 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q46 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q47 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q45 q46
                         have q48 := Tropic.X.NF.sub _ _ _ _ _ _ _ q44 (Tropic.X.NF.atom q4 (Scale.R.val u)) (Tropic.X.NF.atom q4 (Scale.R.val t)) q47
                         have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q49 q45 q50
                         have q53 := Tropic.Op.subRow q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) (Tropic.Op.sub q4 (Scale.R.val u)
                           (Scale.R.val t))
                         have q54 := Tropic.Op.divRow q4 q6 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val (tier z 6)))
                         have q55 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) _ _ q54 (Tropic.Op.oneRow q4)
                         have q56 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                         have q57 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q56 (@Eq.refl Bool true)
                         have q58 := Tropic.X.NF.scale q4 q37 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) (@Cash.Proof.leaf (Hy ℝ)
                           (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩)
                           (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) 0 1 0 0 (@Eq.refl Bool true) q55 (Tropic.X.NF.atom q4 q37) q57
                         have q59 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q60 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q61 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q62 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q60 q61
                         have q63 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q64 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q62 q59 q63
                         have q65 := @Iff.mp (Scale.R.val (1 / (20 * tier z 6)) ≤ Scale.R.val (u - t)) (@Tropic.Good q4 true true (@Tropic.Op.sub q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
                           (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) (Tropic.Op.sub q4 (Scale.R.val u) (Scale.R.val t)))) (@Tropic.Op.leSub q4 _ _) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ gap))
                         have q66 := Tropic.X.D.good _ _ q37 _ _ _ (Tropic.X.NF.sub _ _ _ _ _ _ _ q53 q58 q48 q64) q65
                         have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q68 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q60 q67 q50
                         have q69 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q68 q59 q50
                         have q70 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q71 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q60 q70
                         have q72 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q73 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q71 q59 q72
                         have q75 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q79 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q80 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q79
                         have q81 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q80 rfl
                         have q82 := Tropic.X.NF.scale q4 q9 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val (tier z 6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                           (⟨1, 0, 0⟩) q79) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨20, 0, 0⟩) q79) 0 20 19 0 rfl (@Tropic.Op.scaleMul q4 _ q9 _ 1 20 rfl (@Tropic.Op.castRow q4 20)) (Tropic.X.NF.atom q4 q9) q81
                         have q84 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨0, 1, 19⟩) (⟨20, 0, 0⟩) (⟨0, 1, 0⟩) q80 rfl
                         have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q79 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q89 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q79 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q90 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q91 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q85 q90
                         have q92 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q91
                         have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q95 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q94 q85 q50
                         have q96 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q97 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q85 q96
                         have q99 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                         have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q101 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q102 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q100 q101
                         have q103 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q102
                         have q104 := Tropic.X.D.good _ _ q11 _ _ _ q103 (Tropic.Step.of_zero _ _ false q99)
                         have q105 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q106 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q105 q101
                         have q107 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q106
                         have q108 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                         have q109 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q110 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q109 q105 q50
                         have q111 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q107 q108) q110
                         have q112 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                         have q113 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                           (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 1 (@Cash.Proof.eps
                           (Hy ℝ) (Tropic.X.NF.setup q4)))))
                         have q114 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q109 q112 q113
                         have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 1 (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q116 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q105 q115
                         have q124 := fun (q122 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                           (Tropic.Step.of_zero q4 q11 true q122)
                         have q125 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                         have q126 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                         have q127 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q126
                         have q131 := fun (q129 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q129)
                         have q134 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                         have q135 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q136 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 9 5)))))) 9 rfl rfl
                         have q138 := fun (q128 : Tropic.Cmp q4 q18 q12 q6) => have q132 := (Tropic.Mag.weak _ _ _ _ _ _ q126 _ _ q24 q128 q131 (Tropic.Mag.rootMark q4 q18) :); have q133 := (Tropic.Mag.plus _ _ _ _
                           (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q126 (@Tropic.Step.cost_lb q4 q11) q124 (@Tropic.Mag.rootMark q4 q18)) _ q132 :);
                           have q137 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q134 q135 q8 _ q133 q136 :); (Tropic.Mag.finish _ _ q137 :)
                         have q139 := Tropic.Mag.weak _ _ _ q18 _ _ q126 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q138) q131 q20
                         have q144 := fun (q1 : ¬t < u) => have q42 := (fun (q39 : ¬Tropic.Op.le q4 (Scale.R.val u) (Scale.R.val t)) => q1 (Iff.mpr (@RTrop.lt z.G t u) (Iff.mpr q40 q39)) :); have q43 := (@Iff.mp _ (Tropic.Good q4 true true
                           (Tropic.Op.sub q4 (Scale.R.val u) (Scale.R.val t))) q38 (Classical.byContradiction q42) :); have q52 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q37 _ _ _ q48 q43) q51 :);
                           have q74 := (Tropic.X.D.plus _ _ _ _ _ _ q52 (Tropic.X.D.negate _ _ _ _ _ q66 q69) q73 :); have q76 := (Tropic.X.D.doneNeg _ _ _ _ _ q74 (Tropic.X.NF.atom q4 q37) q75 :); have q77 := (fun
                           (q35 : ¬Tropic.Good q4 true true q37) => q35 q76 :); have q78 := (Iff.mp (@Tropic.Step.inv_good q4 _ _ rfl _ _) (Classical.byContradiction q77) :); have q83 := (Tropic.X.D.good q4 true q9 true (@HMul.hMul
                           (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val (tier z 6))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨20, 0, 0⟩) q79) q82 q78 :);
                           have q86 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q83 q84) (Tropic.X.NF.atom q4 q9) q85 :); have q87 := (fun (q34 : Tropic.Promo q4 true q11 q9) =>
                           Tropic.Step.promo_sign _ _ _ _ q34 q86 :); have q88 := (Tropic.X.D.lack q4 q11 true q9 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q79) (Tropic.X.NF.atom q4 q9) q87 :); have q120 := (fun
                           (q33 : ¬Tropic.Promo q4 true q11 q10) => have q93 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre
                           (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q79)) q92 q33 :); have q98 := (Tropic.X.D.plus _ _ _ _ _ _
                           (Tropic.X.D.negate _ _ _ _ _ q88 q89) (Tropic.X.D.negate _ _ _ _ _ q93 q95) q97 :); have q117 := (Tropic.X.D.plus _ _ _ _ _ _ q98 (Tropic.X.D.plus _ _ _ _ _ _ q104 q111 q114) q116 :);
                           have q118 := (Tropic.X.D.doneNeg _ _ _ _ _ q117 (Tropic.X.NF.atom q4 q11) q100 :); (@Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _
                           (@Q_large _)) q118 :) :); have q121 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q120) :); have q140 := (Tropic.Mag.plus _ _ _ _ q139 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q134 q10 _
                           (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q121 q124 q20) :); have q141 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q125 _ q127) _ q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _
                           (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q121 q124) _ q141 (@Tropic.checked q4 _ _ 9 rfl (@Eq.refl Bool true)) :);
                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q142) :)
                         exact Classical.byContradiction q144)
  have pk := ay.peak.adjust ax.peak lt.le
  refine ⟨⟨s ⊔ x, s, t, le_sup_left, pk,d.floor_aux ay.peak le_sup_left gap.2,
    ?_, ax.extend le_sup_right pk,ay.extend le_rfl ay.peak,ht⟩⟩
  have dr := ay.peak.drop ax.peak lt (by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1
                                          have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
                                          have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                          let q5 := Ej 6
                                          let q6 := Tropic.Step.one q4
                                          have q7 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Ej 10) q6) (@Iff.refl _) q2
                                          have q8 := Tropic.Step.cmp_link q4 (Scale.v feeScale) (Ej 10) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                          let q9 := Tropic.Mag.join q4 (Ej 0) q5
                                          have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q9 (Ej 10)) (Scale.v z.G))
                                          have q11 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                          let q12 := Scale.R.val (Scale.res z.G q5)
                                          let q13 := q5 - q12
                                          let q14 := Q 510000000
                                          let q15 := Tropic.Step.cost q4 q14
                                          let q16 := Scale.R.val u - Scale.R.val t
                                          have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                          let q18 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val (tier z 6))
                                          let q19 := Tropic.Op.inv q4 q18
                                          have q20 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 2
                                            (Tropic.Step.cost q4 q5) 15 rfl rfl
                                          have q21 := Tropic.Mag.marked _ _ _ _ _ q20 (Tropic.Mag.rightMark _ _ _ _ q11)
                                          have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                          have q23 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) q5 q6) (@Iff.refl _) q22
                                          let q24 := Tropic.Step.two q4
                                          have q25 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 1 q5 15 rfl rfl
                                          have q26 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q9 (Ej 10)) (Scale.v z.G))
                                          have q27 := Tropic.Mag.weak _ _ _ q24 _ _ q25 _ _ q20 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q23) q26
                                          have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q6 15 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q27)
                                          have q29 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 0 q6 15 rfl rfl
                                          have q30 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                             (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) 15 rfl rfl
                                          have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q25 q23 q8 _ q28 q30
                                          have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q29)) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl)
                                            (@Tropic.Mag.rightMark q4 _ q9 _ (Tropic.Mag.leftMark _ _ _ _ q10))) _ (@Tropic.Mag.weak q4 _ _ q24 _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 4 _ 15 rfl rfl)
                                            (@Tropic.Step.cost_lb q4 _) (Tropic.Step.cmp_z _ _ _ _ q7) q26))
                                          have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) q7 q8 _ q32 (@Tropic.checked q4 _ _ 15 rfl rfl)
                                          have q34 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
                                          have q35 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 10) (Ej 50) q6) (@Iff.refl _) q34
                                          have q36 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 15 rfl rfl) _ _ q29 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q35) (@Tropic.Mag.rightMark q4 _ _ _ q10)
                                          have q37 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 5 (Ej 50) 15 rfl rfl
                                          have q38 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                             (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 15 5))))) 15 rfl rfl
                                          have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q37 q35 q8 _ q36 q38
                                          have q40 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q33) q39
                                          have q43 := fun (q41 : ¬Tropic.Cmp q4 (Scale.v z.G) q5 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q4 _ _ _ q40 (@Tropic.Mag.forceOut q4 _ _ _ q6 _ q29 q5 _ q25 q41 q8 _ q28 q30))
                                          have q44 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q5) (Classical.byContradiction q43)
                                          have q45 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v z.G) q6 q13) (@Iff.refl _) q44
                                          have q51 := fun (q49 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (@And.left _ _ (@Q_large _))
                                            (Tropic.Step.of_zero q4 q14 true q49)
                                          let q52 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q12 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                          have q53 := Tropic.Op.scaleMul q4 20 q12 q18 1 20 rfl (Tropic.Op.castRow q4 20)
                                          have q54 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) q52
                                          have q55 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q54 rfl
                                          let q56 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q52
                                          have q57 := Tropic.X.NF.scale q4 q12 q18 q56 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨20, 0, 0⟩) q52) 0 20 19 0 rfl q53 (Tropic.X.NF.atom q4 q12) q55
                                          have q59 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) q54 rfl
                                          have q74 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 q9 (Scale.v feeScale))
                                          have q75 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q74)
                                          have q76 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q20 q75) _ (@Tropic.Mag.weak q4 _ _ q24 q5 _ q25 _ _ q20 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q23)
                                            (@Tropic.Mag.twoMark q4 _))
                                          have q77 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q29)) _ q76
                                          have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q25 q23 q8 _ q77 q30
                                          have q79 := Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) q7 q8 _ (@Tropic.Mag.weak q4 _ _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 15 rfl rfl) q6 _ q29 (@And.right _ _
                                            (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rightMark q4 _ q9 _ q74)) (@Tropic.checked q4 _ _ 15 rfl rfl)
                                          have q84 := Tropic.Op.ltNot q4 (Scale.R.val t) (Scale.R.val u)
                                          have q85 := Tropic.Op.leSub q4 (Scale.R.val u) (Scale.R.val t)
                                          have q87 := fun (q83 : Tropic.Good q4 false false q16) => have q86 := (@Iff.mpr _ (Tropic.Good q4 true true q16) q85 (Tropic.Step.of_zero q4 q16 true q83) :);
                                            (Iff.mp q84 (Iff.mp (@RTrop.lt z.G t u) lt) q86 :)
                                          have q96 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 10 q18 15 rfl rfl
                                          have q97 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 12 q12 15 rfl rfl
                                          have q98 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 q9 (Scale.v feeScale))
                                          have q104 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                 (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h =>
                                            q13) (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 11 q19 15 rfl rfl
                                          have q105 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                 (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h =>
                                            q13) (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 9 q16 15 rfl rfl
                                          let q112 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                                          have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q112 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          let q115 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q52)
                                          have q116 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q117 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q112)
                                          have q118 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q116 q117
                                          have q119 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q12) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q12) q118
                                          have q120 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q112 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q121 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q52)
                                          have q122 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q120 q121
                                          have q127 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 q9 (Ej 10)) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q29))
                                          have q133 := Tropic.Op.subRow q4 (Scale.R.val u) (Scale.R.val t)
                                          have q134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                            (⟨1, 0, 0⟩) rfl
                                          have q135 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1
                                            (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                          have q136 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q134 q135
                                          have q137 := Tropic.X.NF.sub _ _ _ _ _ _ _ q133 (Tropic.X.NF.atom q4 (Scale.R.val u)) (Tropic.X.NF.atom q4 (Scale.R.val t)) q136
                                          have q139 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                            (⟨0, 1, 0⟩) rfl
                                          have q140 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                                          have q141 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q139 q134 q140
                                          have q142 := Tropic.Op.subRow q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) q16
                                          have q143 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) _ _
                                            (Tropic.Op.divRow q4 q6 q18) (Tropic.Op.oneRow q4)
                                          have q144 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                                          have q145 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q144 (@Eq.refl Bool true)
                                          have q146 := Tropic.X.NF.scale q4 q19 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                                            (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) 0 1 0 0 (@Eq.refl Bool true) q143 (Tropic.X.NF.atom q4 q19) q145
                                          have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩)
                                            (⟨1, 0, 0⟩) rfl
                                          have q148 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩)
                                            (⟨0, 1, 0⟩) rfl
                                          have q149 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q150 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q148 q149
                                          have q151 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q152 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q147 q150 q151
                                          have q153 := Tropic.X.NF.sub _ _ _ _ _ _ _ q142 q146 q137 q152
                                          have q154 := @Iff.mp (Scale.R.val (1 / (20 * tier z 6)) ≤ Scale.R.val (u - t)) (@Tropic.Good q4 true true (@Tropic.Op.sub q4 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                            (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (20 * tier z 6))) q16)) (@Tropic.Op.leSub q4 _ q16) (@Iff.mp _ _ (@RTrop.le _ _ _) (@And.left _ _ gap))
                                          have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q155 q148 q140
                                          have q157 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q147 q156 q140
                                          have q158 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q153 q154) q157
                                          have q159 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q160 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q148 q159
                                          have q161 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q162 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q147 q160 q161
                                          have q164 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q19 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q170 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q171 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q114 q116 q140
                                          have q173 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q112)
                                          have q174 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q116 q173
                                          have q176 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q14)) (Tropic.Op.eqSub q4 (Ej 0) q14) (And.left (And.right (Ej_trigger 0)))
                                          have q177 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                          have q178 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q179 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q177 q178
                                          have q180 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q14) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q14) q179
                                          have q181 := Tropic.X.D.good _ _ q14 _ _ _ q180 (Tropic.Step.of_zero _ _ false q176)
                                          have q182 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q183 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q120 q182
                                          have q184 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q183
                                          have q185 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                                          have q186 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                          have q187 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q120 q186 q140
                                          have q188 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q14 _ _ _ q184 q185) q187
                                          have q189 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q186 q117
                                          have q190 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q112) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩)
                                            (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                                          have q191 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q189 q190
                                          have q192 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q14 1 (@Cash.Proof.eps (Hy ℝ)
                                            (Tropic.X.NF.setup q4))))
                                          have q193 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q120 q192
                                          have q202 := fun (q200 : Tropic.Good q4 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q200)
                                          have q206 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                 (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h =>
                                            q13) (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 7 q15 15 rfl rfl
                                          have q209 := Tropic.spot_intro q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                                 (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h =>
                                            q13) (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) 8 q14 15 rfl rfl
                                          have q210 := @Iff.mp _ (¬Tropic.Cmp q4 q24 q14 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                          have q211 := Tropic.checked q4 ({ base := 15, env := Tropic.fork q4 5 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5))
                                                                              (Tropic.fork q4 3 (fun h => Ej 10) (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 (Ej 10)) fun h => Ej 50))) (Tropic.fork q4 8 (Tropic.fork q4 6 (fun h => q13)
                                            (Tropic.fork q4 7 (fun h => q15) fun h => q14)) (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => q16) fun h => q18) (Tropic.fork q4 11 (fun h => q19) fun h => q12))) }) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))) 15 rfl rfl
                                          have q213 := fun (q199 : Tropic.Cmp q4 q24 q15 q6) => have q203 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 7 q15 15 rfl rfl) _ _ q29 q199 q202 (Tropic.Mag.rootMark q4 q24) :);
                                            have q204 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ q24 _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q29))) _ q203 :); have q205 := (Tropic.Mag.forceMark _ _ _ _ _
                                            (@Tropic.spot_intro q4 _ 7 q15 15 rfl rfl) _ q204 (@Tropic.checked q4 _ _ 15 rfl (@Eq.refl Bool true)) :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q206 q205) _
                                            (@Tropic.Mag.weak q4 _ q24 q24 q14 _ (@Tropic.spot_intro q4 _ 8 q14 15 rfl rfl) q15 _ q206 (@Tropic.Step.cost_lb q4 q14) q51 (Tropic.Mag.rootMark q4 q24)) :); have q208 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.ofUnit q4 _ q24 _ (@Tropic.Mag.ofOne q4 _ _ q29)) _ q207 :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ q209 q210 q8 _ q208 q211 :); (Tropic.Mag.finish _ _ q212 :)
                                          have q214 := Tropic.Mag.weak _ _ _ q24 _ _ q206 _ _ q209 (Tropic.Step.cost_ub _ _ q213) q202 q26
                                          have q219 := fun (q1 : ¬¬Scale.Tiny feeScale (Scale.R.val (u - t))) => have q81 := (fun (q80 : ¬¬Grow (Scale.v feeScale) 1 (Scale.R.val (u - t))) => q1 (@Iff.mpr _ _ (@Iff.refl _) q80) :);
                                            have q82 := (@Iff.mp _ (¬Tropic.Cmp q4 (Scale.v feeScale) q6 q16) (@Iff.refl _) (Classical.byContradiction q81) :); have q168 := (fun (q47 : Tropic.Promo q4 true q14 q12) => have q62 := (fun
                                            (q48 : ¬Tropic.Cmp q4 q24 q12 q18) => have q58 := (Tropic.X.D.small q4 false q12 false q18 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨20, 0, 0⟩) q52) q57 q48 :);
                                            have q60 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q58 q59) (Tropic.X.NF.atom q4 q12) :); (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q51 q60 :) :);
                                            have q63 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q47) q51 :); have q66 := (fun (q64 : ¬Tropic.Good q4 true false (Tropic.Op.inv q4 q12)) =>
                                            Tropic.Step.promo_sign _ _ _ _ q47 (@Iff.mp _ _ (@Tropic.Step.inv_good q4 q12 _ rfl _ _) (@Tropic.Step.sign_cover q4 _ q64)) :); have q67 := (Iff.mp (@Tropic.Step.inv_good q4 q12 _ rfl _ _)
                                            (Classical.byContradiction q66) :); have q68 := (Tropic.X.D.good q4 true q18 false q12 q56 (Tropic.X.NF.atom q4 q12) q67 :); have q69 := (Tropic.X.D.donePos _ _ _ _
                                            (Tropic.X.D.scale _ _ _ _ _ _ _ _ q68 q55) q57 :); have q70 := (Iff.mpr (Tropic.Step.inv_good q4 q18 q19 rfl true false) q69 :); have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _
                                            (@Tropic.Mag.ofInv q4 _ q18 _ (@Tropic.spot_intro q4 _ 10 q18 15 rfl rfl) q19 _ (@Tropic.spot_intro q4 _ 11 q19 15 rfl rfl) rfl (@Tropic.Step.cmp_link q4 q24 q12 q18
                                            (Classical.byContradiction q62) q63))) _ (Tropic.Mag.marked _ _ _ _ _ q20 q75) :); have q89 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.negUnit q4 _ _
                                            (@Tropic.Mag.ofOne q4 _ _ q29))) _ q88 :); have q94 := (fun (q90 : ¬Tropic.Cmp q4 q24 q18 q12) => have q91 := (Tropic.X.D.small q4 false q18 false q12 q56 (Tropic.X.NF.atom q4 q12) q90 :);
                                            have q92 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q91 q55) q57 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q63 q92 :) :);
                                            have q95 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q63 :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ q96 _ _ q97 (Classical.byContradiction q94) q95 q98 :);
                                            have q100 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q4 _ _ q24 q5 _ q25 _ _ q20 (Tropic.Step.cost_lb q4 q5) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q4 _)) _ q99 :);
                                            have q103 := (fun (q101 : Tropic.Good q4 false false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q63 (@Iff.mp _ _
                                            (Tropic.Step.inv_good q4 q18 q19 rfl false false) q101) :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q127 2) _ (@Tropic.Mag.plus q4 _ _ _
                                            (@Tropic.Mag.strong q4 _ _ _ q16 _ q105 q6 _ q29 q82 q87) _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofInv q4 _ q18 _ q96 q19 _ q104 rfl q95))) :); have q132 := (fun
                                            (q71 : Tropic.Cmp q4 q24 q19 q16) => have q106 := (Tropic.Mag.weak _ _ _ _ _ _ q104 _ _ q105 q71 q103 q98 :); have q111 := (fun (q73 : Tropic.Promo q4 true q12 q5) =>
                                            have q107 := (Tropic.Mag.plus _ _ _ _ q106 _ (@Tropic.Mag.weak q4 _ _ q24 q12 _ q97 q5 _ q25 (@Tropic.Step.promo_cmp q4 q12 q5 _ q73) q63 q98) :); have q108 := (Tropic.Mag.plus _ _ _ _ q89 _
                                            (Tropic.Mag.plus _ _ _ _ q100 _ q107) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 9 q16 15 rfl rfl) _ _ q29 q82 q87 _ q108 (@Tropic.checked q4 _ _ 15 rfl rfl) :);
                                            have q110 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q78 q79) q109 :); (Tropic.Mag.finish _ _ q110 :) :); have q113 := (Tropic.X.D.lack q4 q12 true q5 (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q112) (Tropic.X.NF.atom q4 q5) q111 :); have q125 := (fun (q72 : ¬Tropic.Promo q4 false q12 q13) => have q123 := (Tropic.X.D.plus _ _ _ _ _ _
                                            (Tropic.X.D.negate _ _ _ _ _ q113 q114) (Tropic.X.D.lack q4 q12 false q13 q115 q119 q72) q122 :); have q124 := (Tropic.X.D.doneNeg _ _ _ _ _ q123 (Tropic.X.NF.atom q4 q12) q116 :);
                                            (Tropic.Step.promo_sign _ _ _ _ q47 q124 :) :); have q126 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125) :); have q129 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.weak q4 _ _ q24 q18 _ q96 q12 _ q97 (Classical.byContradiction q94) q95 q26) _ (@Tropic.Mag.plus q4 _ _ _ (@Tropic.Mag.weak q4 _ _ q24 q19 _ q104 q16 _ q105 q71 q103 q26) _
                                            (@Tropic.Mag.weak q4 _ _ q24 q12 _ q97 q13 _ (@Tropic.spot_intro q4 _ 6 q13 15 rfl rfl) q126 q63 q26)) :); have q130 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (@Tropic.spot_intro q4 _ 6 q13 15 rfl rfl) _ _ q29 q45 (Tropic.Step.cmp_link _ q24 _ _ q126 q63) _ (Tropic.Mag.plus _ _ _ _ q128 _ q129) (@Tropic.checked q4 _ _ 15 rfl rfl) :);
                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q130) :) :); have q138 := (Tropic.X.D.small q4 true q19 true q16 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val u) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ)
                                            (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Scale.R.val t) 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))) q137 q132 :);
                                            have q163 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q138 q141) q158 q162 :); have q165 := (Tropic.X.D.doneNeg _ _ _ _ _ q163 (Tropic.X.NF.atom q4 q19) q164 :);
                                            have q166 := (Iff.mp (Tropic.Step.inv_good q4 q18 q19 rfl false false) (Tropic.Step.sign_zero _ _ q70 q165) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q63 q166 :) :);
                                            have q169 := (Tropic.X.D.lack q4 q14 true q12 q56 (Tropic.X.NF.atom q4 q12) q168 :); have q197 := (fun (q46 : ¬Tropic.Promo q4 true q14 q13) => have q172 := (Tropic.X.D.negate _ _ _ _ _
                                            (Tropic.X.D.lack _ _ _ _ _ q119 q46) q171 :); have q175 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q169 q170) q172 q174 :); have q194 := (Tropic.X.D.plus _ _ _ _ _ _ q175
                                            (Tropic.X.D.plus _ _ _ _ _ _ q181 q188 q191) q193 :); have q195 := (Tropic.X.D.doneNeg _ _ _ _ _ q194 (Tropic.X.NF.atom q4 q14) q177 :); (@Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14)
                                            (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (@And.left _ _ (@Q_large _)) q195 :) :); have q198 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q197) :);
                                            have q215 := (Tropic.Mag.plus _ _ _ _ q214 _ (@Tropic.Mag.weak q4 _ _ q24 q14 _ q209 q13 _ (@Tropic.spot_intro q4 _ 6 q13 15 rfl rfl) q198 q51 q26) :); have q216 := (Tropic.Mag.plus _ _ _ _
                                            (@Tropic.Mag.plus q4 _ _ _ q127 _ (@Tropic.Mag.scaleLB q4 _ _ q14 _ (@Tropic.spot_intro q4 _ 7 q15 15 rfl rfl))) _ q215 :); have q217 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                            (@Tropic.spot_intro q4 _ 6 q13 15 rfl rfl) _ _ q29 q45 (Tropic.Step.cmp_link _ q24 _ _ q198 q51) _ q216 (@Tropic.checked q4 _ _ 15 rfl (@Eq.refl Bool true)) :);
                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q40 q217) :)
                                          exact Classical.byContradiction q219))
  rw [Sector.totalLeak_sup] at dr
  have high : (x.mass-s.mass)/8 + p.V.dim/(20*tier z 6) ≤
      d.left t p.base x.lo - d.left t p.base s.lo := by
    unfold credit at c
    rw [d.left_change t u s.lo,show p.V.dim / (20*tier z 6) =
      1 / (20*tier z 6) * p.V.dim by ring]
    linarith only [c,mul_le_mul_of_nonneg_right gap.1 p.V.dim_nonneg,
      mul_le_mul_of_nonneg_left s.lo.dim_le (sub_nonneg.mpr lt.le)]
  have l := pk.left_mono le_sup_right
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q4 := (Sector.mass (s ⊔ x) - Sector.mass s) / 8
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 38)
   let q6 := tier z 6
   let q7 := dim p.V / (40 * q6)
   let q8 := q4 + q7
   let q9 := left d t (base p) s.lo
   let q10 := left d t (base p) (s ⊔ x).lo - q9
   have q11 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := Ej 0
   let q15 := Ej 5
   let q16 := Tropic.Step.one q13
   have q17 := @Iff.mp _ (¬Tropic.Cmp q13 q14 q15 q16) (@Iff.refl _) q11
   let q18 := Scale.v compileScale
   have q19 := Tropic.Step.cmp_link q13 q18 q15 q16 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17)
   let q20 := Ej 6
   let q21 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q14 q15) q20
   let q22 := Ej 10
   let q23 := Tropic.Mag.join q13 (Tropic.Mag.join q13 q21 q22) (Scale.v z.G)
   have q24 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q23)
   have q25 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q24)
   let q26 := Scale.R.val (Scale.res z.G q20)
   let q27 := q20 - q26
   let q28 := Q 510000000
   let q29 := Tropic.Step.cost q13 q18
   let q30 := Scale.R.val (Sector.mass (s ⊔ x)) - Scale.R.val (Sector.mass x)
   let q31 := Scale.R.val (dim p.V)
   let q32 := Tropic.Op.mul q13 q30 q27
   let q33 := Tropic.Op.mul q13 q30 q20
   let q34 := Tropic.Step.cost q13 q28
   let q35 := Tropic.Op.mul q13 q26 q30
   let q36 := Scale.R.val (left d t (base p) x.lo)
   let q37 := q36 - Scale.R.val (left d t (base p) (s ⊔ x).lo)
   let q38 := max q37 0
   let q39 := Tropic.Op.mul q13 q26 q38
   let q40 := Scale.R.val (left d t (base p) (s ⊔ x).lo)
   let q41 := Scale.R.val q9
   let q42 := q40 - q41
   let q43 := Tropic.Op.mul q13 q42 q27
   let q44 := Scale.R.val (left d t (base p) x.lo) - q41
   let q45 := Tropic.Op.mul q13 q44 q27
   let q46 := Tropic.Op.mul q13 q38 q20
   let q47 : (Tropic.Basis q13) := { base := 21, env := Tropic.fork q13 12 (Tropic.fork q13 5 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q16) (Tropic.fork q13 1 (fun h => q15) fun h => Tropic.Step.cost q13 q15)) (Tropic.fork q13 3
                                       (fun h => q20) (Tropic.fork q13 4 (fun h => Tropic.Step.cost q13 q20) fun h => q22))) (Tropic.fork q13 8 (Tropic.fork q13 6 (fun h => Tropic.Step.cost q13 q22) (Tropic.fork q13 7 (fun h => Ej 50)
                                       fun h => q27)) (Tropic.fork q13 10 (Tropic.fork q13 9 (fun h => q28) fun h => q29) (Tropic.fork q13 11 (fun h => q18) fun h => q30)))) (Tropic.fork q13 18 (Tropic.fork q13 15 (Tropic.fork q13 13
     (fun h => q31) (Tropic.fork q13 14 (fun h => q32) fun h => q33)) (Tropic.fork q13 16 (fun h => q34) (Tropic.fork q13 17 (fun h => q26) fun h => q35))) (Tropic.fork q13 21 (Tropic.fork q13 19 (fun h => q38) (Tropic.fork q13 20 (fun h =>
     q39) fun h => q42)) (Tropic.fork q13 23 (Tropic.fork q13 22 (fun h => q43) fun h => q44) (Tropic.fork q13 24 (fun h => q45) fun h => q46)))) }
   have q48 := Tropic.spot_intro q13 q47 2 (Tropic.Step.cost q13 q15) 21 rfl rfl
   have q49 := Tropic.Mag.marked _ _ _ _ _ q48 (Tropic.Mag.rightMark _ _ _ _ q25)
   let q50 := Tropic.Step.two q13
   have q51 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q13 q15) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q13 q23)
   have q52 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 _ _ _ (@Tropic.Mag.ofOne q13 _ _ (@Tropic.spot_intro q13 _ 0 q16 21 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q49 _ q51)
   have q53 := Tropic.checked q13 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) 21 rfl rfl
   have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) q17 q19 _ q52 q53
   have q55 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl)
   have q56 := Tropic.spot_intro q13 q47 4 (Tropic.Step.cost q13 q20) 21 rfl rfl
   have q57 := Tropic.Mag.marked _ _ _ _ _ q56 (@Tropic.Mag.rightMark q13 q23 _ q20 (Tropic.Mag.leftMark _ _ _ _ q24))
   have q58 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 6 rfl)
   have q59 := @Iff.mp _ (¬Tropic.Cmp q13 q15 q20 q16) (@Iff.refl _) q58
   have q60 := Tropic.Mag.weak q13 q47 q23 q50 q20 (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) (Tropic.Step.cost q13 q20) (Tropic.Pack.spot (Nat.pow 21 4)) q56 (Tropic.Step.cost_lb q13 q20)
     (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q13 q23)
   have q61 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q55) _ (Tropic.Mag.plus _ _ _ _ q57 _ q60)
   have q62 := Tropic.checked q13 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 3))))))) 21 rfl rfl
   have q63 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q59 q19 _ q61 q62
   have q64 := Tropic.spot_intro q13 q47 6 (Tropic.Step.cost q13 q22) 21 rfl rfl
   have q65 := Tropic.Mag.marked _ _ _ _ _ q64 (Tropic.Mag.rightMark _ _ _ _ q24)
   have q66 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 10 rfl)
   have q67 := @Iff.mp _ (¬Tropic.Cmp q13 q20 q22 q16) (@Iff.refl _) q66
   have q68 := Tropic.Mag.weak q13 q47 q23 q50 q22 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro q13 q47 5 q22 21 rfl rfl) (Tropic.Step.cost q13 q22) (Tropic.Pack.spot (Nat.pow 21 6)) q64 (Tropic.Step.cost_lb q13 q22)
     (Tropic.Step.cmp_z _ _ _ _ q67) (Tropic.Mag.twoMark q13 q23)
   have q69 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q23 _ q55) _ (Tropic.Mag.plus _ _ _ _ q65 _ q68)
   have q70 := Tropic.checked q13 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))))) 21 rfl rfl
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 5 q22 21 rfl rfl) q67 q19 _ q69 q70
   have q72 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q54 q63) q71
   have q73 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
   have q74 := @Iff.mp _ (¬Tropic.Cmp q13 q22 (Ej 50) q16) (@Iff.refl _) q73
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 7 (Ej 50) 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q74) (@Tropic.Mag.rightMark q13 q23 _ _
     (Tropic.Mag.rootMark q13 q23))
   have q76 := Tropic.checked q13 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 7))))) 21 rfl rfl
   have q77 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 7 (Ej 50) 21 rfl rfl) q74 q19 _ q75 q76
   have q80 := fun (q78 : ¬Tropic.Cmp q13 (Scale.v z.G) q20 q16) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q13 q23 _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q77) (@Tropic.Mag.forceOut q13 q47 q23 _ q16 _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q20 _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q78 q19 _ q61 q62))
   have q81 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q20) (Classical.byContradiction q80)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v z.G) q16 q27) (@Iff.refl _) q81
   let q84 := Tropic.Step.zero q13
   let q86 := Tropic.Mag.join q13 q21 (Scale.v feeScale)
   have q87 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q13 q86)
   have q88 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q87)
   have q89 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q13 q15) (Tropic.Step.cmp_z _ _ _ _ q17) (Tropic.Mag.twoMark q13 q86)
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q48 q88) _ q89
   have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 _ _ q55) _ q90
   have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) q17 q19 _ q91 q53
   have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q55) _ (@Tropic.Mag.plus q13 q47 q86 _ (@Tropic.Mag.marked q13 q47 q86 q20 _ q56 (@Tropic.Mag.rightMark q13 q86 _ q20 q87)) _ (@Tropic.Mag.weak q13 q47 q86 q50 q20 _
     (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q13 q20) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q13 q86)))
   have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q59 q19 _ q93 q62
   have q95 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q86)
   have q96 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 5 q22 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q67) q95
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 5 q22 21 rfl rfl) q67 q19 _ q96 (@Tropic.checked q13 q47 _ 21 rfl rfl)
   have q98 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q94) q97
   let q101 := Scale.R.val q4 + Scale.R.val q7
   let q102 := Tropic.Op.sub q13 q101 q42
   let q103 := Tropic.Op.mul q13 q26 q102
   have q106 := fun (q104 : Tropic.Good q13 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q13 true true q28) (Tropic.Op.ltNot q13 q84 q28) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q13 q28 true q104)
   have q120 := fun (q118 : ¬Tropic.Good q13 true false q31) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q31) (¬Tropic.Good q13 true true q31) (Tropic.Op.ltNot q13 q84 q31) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
     (@tape_size z qi1 m p))) (Tropic.Step.sign_cover _ _ q118)
   let q121 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q122 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q121
   have q123 := Tropic.X.D.good _ _ q103 _ _ q122 (Tropic.X.NF.atom q13 q31) (Classical.byContradiction q120)
   have q124 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q121
   have q125 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 39⟩) (⟨1, 0, 0⟩) (⟨1, 0, 39⟩) q124 (@Eq.refl Bool true)
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 39⟩) q121
   have q127 := Tropic.X.D.scale q13 true q103 false 1 39 q122 q126 q123 q125
   have q128 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q13 8)
   let q129 := Scale.R.val (Sector.mass x)
   let q130 := Scale.R.val (Sector.mass s)
   let q131 := q129 - q130
   let q132 := Tropic.Op.inv q13 8
   let q133 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Sector.mass x - Sector.mass s)) (@Scale.R.val z.G 8)
   have q134 := Tropic.Op.flipMul q13 q131 q132 q133 (Tropic.Op.divRow q13 q131 8)
   let q135 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q130 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q135 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q137 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q129 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q138 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q137)
   have q139 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q136 q138
   have q140 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q129 q130) (Tropic.X.NF.atom q13 q129) (Tropic.X.NF.atom q13 q130) q139
   have q141 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q135
   have q142 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 7⟩) (⟨0, 1, 0⟩) (⟨0, 1, 7⟩) q141 rfl
   have q143 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q137
   have q144 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) q143 rfl
   let q145 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 7⟩) q135
   let q146 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q137
   have q147 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q145 q146
   have q148 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q142 q144 q147
   let q149 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q145 q146
   have q150 := Tropic.X.NF.scale q13 q131 q133 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q135) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13)
     (⟨1, 0, 0⟩) q137)) q149 7 1 0 7 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q134 q128) q140 q148
   have q151 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
   let q152 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 20) (Scale.R.val q6)
   let q153 := Tropic.Op.inv q13 q152
   let q154 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q153 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q155 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q154
   have q156 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q31 _ _ _ 1 q155
   have q157 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q156 (@Eq.refl Bool true)
   let q158 := q31 / Scale.R.val (20 * q6)
   have q159 := Tropic.X.NF.mul _ q31 _ q158 _ _ _ (Tropic.Op.divRow q13 q31 q152) (Tropic.X.NF.atom q13 q31) (Tropic.X.NF.atom q13 q153) q157
   let q160 := Scale.R.val ((Sector.mass x - Sector.mass s) / 8) + Scale.R.val (dim p.V / (20 * q6))
   let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q31 (nat_lit 1) q154)
   have q162 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q149 q161
   have q163 := Tropic.X.NF.add q13 q133 q158 q160 q149 q161 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q149 q161) (@Eq.refl (Hy ℝ) q160) q150 q159 q162
   have q164 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q146
   let q165 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q165 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q167 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q166 q164
   have q168 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q167 q147
   have q169 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q161
   let q170 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q171 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q170 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q172 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q171 q169
   have q173 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q168 q172 q162
   have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q170 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q165)
   have q176 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q174 q175
   have q177 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q36 q41) (Tropic.X.NF.atom q13 q36) (Tropic.X.NF.atom q13 q41) q176
   have q178 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q160 q44) q163 q177 q173
   have q179 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q143
   have q180 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q179 rfl
   have q181 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q165
   have q182 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q181
   have q183 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q182 rfl
   let q184 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q137
   let q185 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q184
   let q186 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q165
   let q187 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q186
   have q188 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q185 q187
   have q189 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q180 q183 q188
   let q190 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q191 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q190
   have q192 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q130 _ _ _ 1 q191
   have q193 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) q192 (@Eq.refl Bool true)
   let q194 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q130 (nat_lit 1) q190
   let q195 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 7⟩) q194
   let q196 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q187 q185
   have q197 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q195 q196
   have q198 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q193 q189 q197
   have q199 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q170
   have q200 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q199
   have q201 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q200 rfl
   have q202 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q155
   let q203 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q154
   have q204 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q13) q31 q190 q154 q203 1 q202
   have q205 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q204 (@Eq.refl Bool true)
   let q206 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q170
   let q207 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q206
   let q208 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q31 (nat_lit 1) q203
   let q209 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q208
   have q210 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q207 q209
   have q211 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q201 q205 q210
   have q212 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q196 q195) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q207 q209)
   have q213 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q198 q211 q212
   let q214 := Tropic.Op.mul q13 q26 (Tropic.Op.sub q13 q160 q44)
   have q215 := Tropic.X.NF.mul _ q26 _ q214 _ _ _ rfl (Tropic.X.NF.atom q13 q26) q178 q213
   have q216 := Tropic.Op.leSub q13 q160 q44
   have q217 := Iff.mp (@RTrop.le _ _ _) high
   have q218 := (Iff.mp q216 (by exact_mod_cast q217) : (Tropic.Good q13 true true (Tropic.Op.sub q13 q160 q44)))
   have q220 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q222 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q208 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q223 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q206
   let q224 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q208
   have q225 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q207 q209 q223 q224 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q221 q222 q220
   have q226 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q194 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q227 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q228 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q184 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   let q229 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q186
   have q230 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q187 q185 q229 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 7⟩) q184) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q227 q228 q220
   have q231 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q230 q226 q220
   have q232 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q225 q231 q220
   let q234 := Scale.R.val (Sector.mass (s ⊔ x))
   have q235 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q137 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q236 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q234 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q237 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q236
   have q238 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q237
   have q239 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q235 q238
   have q240 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q234 q129) (Tropic.X.NF.atom q13 q234) (Tropic.X.NF.atom q13 q129) q239
   have q241 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q179 rfl
   have q242 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q234 _ _ _ 1 q191
   have q243 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q242 rfl
   let q244 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q184
   let q245 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q234 (nat_lit 1) q190
   let q246 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q245
   have q247 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q244 q246
   have q248 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q241 q243 q247
   let q249 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q190
   let q250 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q137) q237
   have q251 := Tropic.X.NF.mul q13 q26 q30 q35 q249 q250 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q246 q244) (@Eq.refl (Hy ℝ) q35) (Tropic.X.NF.atom q13 q26) q240 q248
   let q255 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Sector.mass (s ⊔ x) - Sector.mass s)) (@Scale.R.val z.G 8)
   have q256 := Tropic.Op.flipMul q13 (q234 - q130) q132 q255 (@Tropic.Op.divRow q13 _ _)
   have q257 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q136 q238
   have q258 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q234 q130) (Tropic.X.NF.atom q13 q234) (Tropic.X.NF.atom q13 q130) q257
   have q259 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q236
   have q260 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 7⟩) (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) q259 rfl
   let q261 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q236
   have q262 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q145 q261
   have q263 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q142 q260 q262
   let q264 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q145 q261
   have q265 := Tropic.X.NF.scale q13 (q234 - q130) q255 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q135) q237) q264 7 1 0 7 (@Eq.refl Bool true)
     (Tropic.Op.scaleMul _ _ _ _ _ _ q256 q128) q258 q263
   let q266 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 40) (Scale.R.val q6)
   let q267 := Tropic.Op.inv q13 q266
   let q268 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q267 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q269 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q268
   have q270 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q31 _ _ _ 1 q269
   have q271 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q270 (@Eq.refl Bool true)
   let q272 := q31 / Scale.R.val (40 * q6)
   have q273 := Tropic.X.NF.mul _ q31 _ q272 _ _ _ (Tropic.Op.divRow q13 q31 q266) (Tropic.X.NF.atom q13 q31) (Tropic.X.NF.atom q13 q267) q271
   let q274 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q31 (nat_lit 1) q268)
   have q275 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q261 q274
   let q276 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q274 q261
   have q277 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q145 q276
   have q278 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q275 q277
   have q279 := Tropic.X.NF.add q13 q255 q272 q101 q264 q274 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q145 q276) (@Eq.refl (Hy ℝ) q101) q265 q273 q278
   have q280 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q274 q261
   have q281 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q274
   have q282 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q171 q281
   have q283 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q261
   let q284 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q284 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q286 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q285 q283
   have q287 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q282 q286 q280
   have q288 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q287 q277
   have q289 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q284)
   have q290 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q174 q289
   have q291 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q40 q41) (Tropic.X.NF.atom q13 q40) (Tropic.X.NF.atom q13 q41) q290
   have q292 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q101 q42) q279 q291 q288
   have q293 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q269
   let q294 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q268
   have q295 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q13) q31 q190 q268 q294 1 q293
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 (@Eq.refl Bool true)
   let q297 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q31 (nat_lit 1) q294
   let q298 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q297
   have q299 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q298 q207
   have q300 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q296 q201 q299
   have q301 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) q242 rfl
   have q302 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q284
   have q303 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q302
   have q304 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q303 rfl
   let q305 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q284
   let q306 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q305
   let q307 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q245
   have q308 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q306 q307
   have q309 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q304 q301 q308
   let q310 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q298 q207
   let q311 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q306 q307
   have q312 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q310 q311
   have q313 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q300 q309 q312
   have q314 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q195 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q310 q311)
   have q315 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q193 q313 q314
   have q316 := Tropic.X.NF.mul _ q26 _ q103 _ _ _ rfl (Tropic.X.NF.atom q13 q26) q292 q315
   have q317 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q297
   have q318 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q317 (@Eq.refl Bool true)
   have q319 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q206
   have q320 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q319 (@Eq.refl Bool true)
   let q321 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q297
   let q322 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q206
   have q323 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q321 q322
   have q324 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q318 q320 q323
   have q325 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q305
   have q326 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) q325 (@Eq.refl Bool true)
   have q327 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q245
   have q328 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 7⟩) (⟨5, 0, 0⟩) q327 rfl
   let q329 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q305
   let q330 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨5, 0, 0⟩) q245
   have q331 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q329 q330
   have q332 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q326 q328 q331
   let q333 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q321 q322
   let q334 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q329 q330
   have q335 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q333 q334
   have q336 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q324 q332 q335
   have q337 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q194
   have q338 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 5, 0⟩) q337 (@Eq.refl Bool true)
   have q339 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q333 q334) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q194)
   have q340 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q336 q338 q339
   have q342 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨0, 1, 7⟩) (⟨5, 0, 0⟩) q337 rfl
   have q343 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q186
   have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) q343 (@Eq.refl Bool true)
   have q345 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q184
   have q346 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 7⟩) (⟨0, 5, 0⟩) q345 rfl
   let q347 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q186
   let q348 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q184
   have q349 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q347 q348
   have q350 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q344 q346 q349
   let q351 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q347 q348
   let q352 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨5, 0, 0⟩) q194
   have q353 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q351 q352
   have q354 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q350 q342 q353
   have q355 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q319 rfl
   have q356 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q208
   have q357 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q356 (@Eq.refl Bool true)
   let q358 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q206
   let q359 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q208
   have q360 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q358 q359
   have q361 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q355 q357 q360
   have q362 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q358 q359) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q351 q352)
   have q363 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q361 q354 q362
   have q365 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q206 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q366 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q321
   have q367 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q321 q322 q358 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q321 q365 q366
   have q368 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q329 q359
   let q369 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q359 q329
   have q370 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q369 q330
   have q371 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q368 q370
   let q372 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q369 q330
   have q373 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q321 q372
   have q374 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q367 q371 q373
   have q375 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q194 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q376 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q351
   have q377 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q351 q352 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q194) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q351 q375 q376
   have q378 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q321 q372) q351
   have q379 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q374 q377 q378
   have q380 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q137
   have q381 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q380
   have q382 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q381 rfl
   let q383 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   have q384 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q383
   have q385 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q129 _ _ _ 1 q384
   have q386 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q385 rfl
   let q387 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q129 (nat_lit 1) q383
   let q388 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q387
   let q389 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q184
   have q390 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q388 q389
   have q391 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q386 q382 q390
   have q392 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q190
   have q393 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q234 _ _ _ 1 q392
   have q394 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q393 rfl
   have q395 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q234 _ _ _ 1 q384
   have q396 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q395 rfl
   let q397 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q234 (nat_lit 1) q383
   let q398 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q397
   let q399 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q245
   have q400 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q398 q399
   have q401 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q396 q394 q400
   have q402 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q388 q399
   have q403 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q389 q398
   have q404 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q388 q399) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q398 q389)
   have q405 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q402 q403 q404
   have q406 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q391 q401 q405
   have q407 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q190 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q408 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q383
   have q409 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q408
   have q410 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q407 q409
   have q411 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q20 q26) (Tropic.X.NF.atom q13 q20) (Tropic.X.NF.atom q13 q26) q410
   have q412 := Tropic.X.NF.mul _ _ _ q32 _ _ _ (@Eq.refl (Hy ℝ) q32) q240 q411 q406
   have q417 := fun (q415 : Tropic.Good q13 false false q31) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q31) (¬Tropic.Good q13 true true q31) (Tropic.Op.ltNot q13 q84 q31) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _
     (@tape_size z qi1 m p))) (Tropic.Step.of_zero q13 q31 true q415)
   have q420 := Tropic.Mag.ofUnit _ _ q23 _ (Tropic.Mag.negUnit _ _ _ q55)
   have q427 := fun (q425 : ¬Tropic.Cmp q13 q18 q16 q31) => @Iff.mp _ (¬¬Grow q18 1 q31) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@tape_size z qi1 m p))) (@Iff.mpr _ _ (@Iff.refl _) q425)
   have q429 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q55)
   have q432 := fun (q430 : Tropic.Good q13 false false q29) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q430)
   have q437 := fun (q428 : Tropic.Cmp q13 q50 q29 q16) => have q433 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q428 q432 (Tropic.Mag.twoMark q13 q14) :);
     have q434 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q429 _ q433) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q435 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q17) q434 :); have q436 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 1 q15 21 rfl rfl) q17 q19 _ q435 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q436 :)
   have q438 := Tropic.Mag.weak q13 q47 q23 q50 q29 (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 21 11)) (Tropic.spot_intro q13 q47 11 q18 21 rfl rfl)
     (Tropic.Step.cost_ub _ _ q437) q432 (Tropic.Mag.twoMark q13 q23)
   have q439 := Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.cost_ub _ _ q437) q432
   have q440 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 11 q18 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q439 (Tropic.Mag.rightMark _ _ _ _ q25)
   have q441 := Tropic.Mag.plus _ _ _ _ q420 _ (Tropic.Mag.plus _ _ _ _ q438 _ q440)
   have q442 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) _ q441 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true))
   have q443 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) (Classical.byContradiction q427) q19 q442
   have q453 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q387
   have q454 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) q453 (@Eq.refl Bool true)
   have q455 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨5, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 5, 0⟩) q327 rfl
   let q456 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q387
   let q457 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q245
   have q458 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q456 q457
   have q459 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q454 q455 q458
   have q460 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q397
   have q461 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q460 (@Eq.refl Bool true)
   have q462 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨5, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) q345 rfl
   let q463 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨5, 0, 0⟩) q397
   let q464 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨5, 0, 0⟩) q184
   have q465 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q463 q464
   have q466 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q461 q462 q465
   let q467 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q463 q464
   have q468 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q456 q457) q467
   have q469 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q459 q466 q468
   have q471 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q285 q175
   have q472 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q36 q40) (Tropic.X.NF.atom q13 q36) (Tropic.X.NF.atom q13 q40) q471
   have q473 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q284 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q474 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))
   let q475 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q474
   have q476 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q475
   have q477 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q473 q476
   have q478 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q166 q477 q476
   have q479 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q38 q37) (Tropic.X.NF.atom q13 q38) q472 q478
   have q480 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q303 rfl
   have q481 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q474
   have q482 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q481
   have q483 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q482 rfl
   let q484 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q305
   let q485 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q26 (nat_lit 1) q474
   let q486 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q485
   have q487 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q484 q486
   have q488 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q480 q483 q487
   have q489 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q187 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q484 q486)
   have q490 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q183 q488 q489
   let q491 := Tropic.Op.sub q13 q38 q37
   let q492 := Tropic.Op.mul q13 q26 q491
   have q493 := Tropic.X.NF.mul _ q26 _ q492 _ _ _ rfl (Tropic.X.NF.atom q13 q26) q479 q490
   have q496 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) q343 rfl
   have q497 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q325 rfl
   have q498 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q485
   have q499 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q498 (@Eq.refl Bool true)
   let q500 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q305
   let q501 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q485
   have q502 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q500 q501
   have q503 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q497 q499 q502
   let q504 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q186
   have q505 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q500 q501) q504
   have q506 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q503 q496 q505
   have q507 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q467 q504
   have q508 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q457 q501
   let q509 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q457 q501
   have q510 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q500 q509
   have q511 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q508 q510
   let q512 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q500 q509
   have q513 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q456 q512
   have q514 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q511 q513
   have q515 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q456 q512) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q504 q467)
   have q516 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q514 q507 q515
   have q518 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q321 q456
   have q519 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q305 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q520 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q359
   have q521 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q359 q329 q500 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q359 q519 q520
   have q522 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q245 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q523 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q501
   have q524 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q457 q501 q330 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q501 q522 q523
   have q525 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q359 q501
   let q526 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q359 q501
   have q527 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q369 q330 q500 q509 q359 q501 q526 q521 q524 q525
   let q528 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q321 q456
   have q529 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q528 q526
   have q530 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q518 q527 q529
   have q531 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q186 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q532 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q184 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q533 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q463
   have q534 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q463 q464 q348 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q463 q532 q533
   have q535 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q463
   have q536 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q347 q348 q504 q467 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q463 q463 q531 q534 q535
   have q537 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q528 q526) q463
   have q538 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q530 q536 q537
   have q541 := Tropic.Mag.ofUnit _ _ q86 _ (Tropic.Mag.negUnit _ _ _ q55)
   have q542 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 11 q18 21 rfl rfl) (Tropic.Step.cost_ub _ _ q437) q432 (Tropic.Mag.twoMark q13 q86)
   have q543 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 11 q18 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q439 q88
   have q544 := Tropic.Mag.plus _ _ _ _ q541 _ (Tropic.Mag.plus _ _ _ _ q542 _ q543)
   have q545 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q47 10 q29 21 rfl rfl) _ q544 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true))
   have q546 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) (Classical.byContradiction q427) q19 q545
   have q547 := Tropic.Mag.marked _ _ _ _ _ q56 (@Tropic.Mag.rightMark q13 q86 _ q20 q87)
   have q548 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) _ _ q56 (Tropic.Step.cost_lb q13 q20) (Tropic.Step.cmp_z _ _ _ _ q59) (Tropic.Mag.twoMark q13 q86)
   have q555 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q388 q398
   have q556 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q386 q396 q555
   have q557 := Tropic.X.NF.mul _ _ _ q33 _ _ _ (@Eq.refl (Hy ℝ) q33) q240 (Tropic.X.NF.atom q13 q20) q556
   have q558 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) q453 rfl
   have q559 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q460 rfl
   let q560 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨5, 0, 0⟩) q387
   let q561 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) q397
   have q562 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q560 q561
   have q563 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q558 q559 q562
   have q565 := Tropic.X.NF.mul _ q26 q38 q39 _ _ _ rfl (Tropic.X.NF.atom q13 q26) (Tropic.X.NF.atom q13 q38) q483
   have q566 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q498 rfl
   let q567 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q485
   have q569 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q560 q567
   have q570 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q560 q567) q561
   have q571 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q569 q570
   have q572 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q293 rfl
   let q573 := Tropic.Op.mul q13 q266 q267
   have q574 := Tropic.Op.scaleMul q13 40 q26 q266 1 40 rfl (Tropic.Op.castRow q13 40)
   have q575 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q392 rfl
   let q576 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q190
   have q577 := Tropic.X.NF.scale q13 q26 q266 q249 q576 0 40 39 0 rfl q574 (Tropic.X.NF.atom q13 q26) q575
   have q578 := Tropic.X.NF.mul _ q266 _ q573 _ _ _ (@Eq.refl (Hy ℝ) q573) q577 (Tropic.X.NF.atom q13 q267) q572
   have q579 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q580 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q294)
   have q581 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q579 q580
   have q582 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q573 q16) q578 (Tropic.X.NF.one q13) q581
   have q583 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q124 rfl
   have q584 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q294
   have q585 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q13) q31 q294 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) q294 1 q584
   have q586 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q585 (@Eq.refl Bool true)
   let q587 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q121
   have q588 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q587 q321
   have q589 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q583 q586 q588
   have q592 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 39⟩) (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) q392 rfl
   have q600 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q297 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q601 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q602 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q297
   have q603 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q321 q587 q602 q122 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q600 q601 q220
   have q604 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q202 rfl
   let q605 := Tropic.Op.mul q13 q152 q153
   have q606 := Tropic.Op.scaleMul q13 20 q26 q152 1 20 rfl (Tropic.Op.castRow q13 20)
   have q607 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q392 rfl
   let q608 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨20, 0, 0⟩) q190
   have q609 := Tropic.X.NF.scale q13 q26 q152 q249 q608 0 20 19 0 rfl q606 (Tropic.X.NF.atom q13 q26) q607
   have q610 := Tropic.X.NF.mul _ q152 _ q605 _ _ _ (@Eq.refl (Hy ℝ) q605) q609 (Tropic.X.NF.atom q13 q153) q604
   have q611 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨20, 0, 0⟩) q203)
   have q612 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q579 q611
   have q613 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q605 q16) q610 (Tropic.X.NF.one q13) q612
   have q614 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q203
   have q615 := @Cash.Proof.preR (Hy ℝ) (Tropic.X.NF.setup q13) q31 q203 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)) q203 1 q614
   have q616 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) (⟨20, 0, 0⟩) q615 (@Eq.refl Bool true)
   have q617 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q587 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨20, 0, 0⟩) q208)
   have q618 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q583 q616 q617
   have q621 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) q392 rfl
   have q629 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) q356 rfl
   have q630 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q124 rfl
   let q631 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q208
   have q632 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q631 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 2, 0⟩) q121)
   have q633 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q629 q630 q632
   have q634 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q602 q631
   have q635 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q121 (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
   let q636 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q602 q631
   have q637 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q636 q587
   have q638 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q634 q635 q637
   have q640 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q561 q587
   have q641 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q560 q602
   have q642 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q567 q631
   let q643 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q602 q560
   let q644 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q631 q567
   have q645 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q643 q644
   have q646 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q641 q642 q645
   have q647 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q643 q644) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q561 q587)
   have q648 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q646 q640 q647
   have q650 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q387 (⟨0, 5, 0⟩) (⟨5, 0, 0⟩) rfl
   have q651 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q321 q456 q602 q560 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q600 q650 q220
   have q652 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q208 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q653 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q485 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q654 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q359 q501 q631 q567 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q652 q653 q220
   have q655 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q528 q526 q643 q644 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q651 q654 q220
   have q656 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q397 (⟨5, 0, 0⟩) (⟨0, 5, 0⟩) rfl
   have q657 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q587
   have q658 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q561 q587 q463 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q587 q656 q657
   have q659 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q528 q526) q463 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q643 q644) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q561 q587) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q587 q587 q655 q658 q657
   have q675 := Tropic.Mag.scaleLB _ _ q23 _ _ (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl)
   have q677 := Tropic.Mag.ofUnit _ _ q50 _ (Tropic.Mag.negUnit _ _ _ q55)
   have q680 := fun (q678 : Tropic.Good q13 false false q34) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q678)
   have q684 := Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl) (Tropic.Step.cost_lb q13 q28) q106 (Tropic.Mag.rootMark q13 q50)
   have q686 := @Iff.mp _ (¬Tropic.Cmp q13 q50 q28 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q687 := Tropic.checked q13 q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) 21 rfl rfl
   have q689 := fun (q676 : Tropic.Cmp q13 q50 q34 q16) => have q681 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q676 q680 (Tropic.Mag.rootMark q13 q50) :);
     have q682 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q677 _ q681) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :);
     have q683 := (Tropic.Mag.marked q13 q47 q50 q28 (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl) q682 :); have q685 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q50 _ q55) _
     (Tropic.Mag.plus _ _ _ _ q683 _ q684) :); have q688 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) q686 q19 _ q685 q687 :);
     (Tropic.Mag.finish _ _ q688 :)
   have q690 := Tropic.Mag.weak q13 q47 q23 q50 q34 (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.spot_intro q13 q47 16 q34 21 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl)
     (Tropic.Step.cost_ub _ _ q689) q680 (Tropic.Mag.twoMark q13 q23)
   have q691 := Tropic.Mag.plus _ _ _ _ q420 _ (Tropic.Mag.plus _ _ _ _ q675 _ q690)
   have q698 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q699 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q397 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q700 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q388 q398 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q387) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q397) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q698 q699 q220
   have q702 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q399 q389
   have q703 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q399
   have q704 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) q388 q399 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q387) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q399 q698 q703
   have q705 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q389
   have q706 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) q398 q389 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q397) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q389 q699 q705
   have q707 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q704 q706 q702
   have q709 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q245 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q710 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q711 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q709 q710 q220
   have q720 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 7⟩) (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) q327 rfl
   have q721 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 7⟩) (⟨0, 1, 0⟩) (⟨1, 0, 7⟩) q345 rfl
   let q722 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 7⟩) q245
   have q723 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q722 q185
   have q724 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q720 q721 q723
   have q726 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q224 q722
   let q727 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q224 q722
   have q728 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q223 q727
   have q729 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q726 q728
   have q730 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q184 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q731 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q229
   have q732 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q229 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 7⟩) q184) q185 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q229 q730 q731
   let q733 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 7⟩) q194
   have q734 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q229 q733
   have q735 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q732 q734
   let q736 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q223 q727
   have q737 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q736 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q229 q733)
   have q738 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q729 q735 q737
   have q739 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q126 q733
   let q740 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q733 q126
   have q741 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q229 q740
   have q742 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q739 q741
   have q743 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q736 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q229 q740)
   have q744 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q742 q743
   have q746 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q485 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q747 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q485
   have q749 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q484
   have q750 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q484 q486 q747 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q484 q746 q749
   have q751 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q484 q187
   have q752 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q484 q486) q187 q747 q484 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q484 q187) q750 q751
   have q755 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 39⟩) (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) q317 rfl
   have q756 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 39⟩) (⟨0, 1, 0⟩) (⟨1, 0, 39⟩) q124 rfl
   let q757 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q297
   have q758 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q757 q126
   have q759 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q755 q756 q758
   have q761 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 19⟩) (⟨20, 0, 0⟩) (⟨1, 0, 0⟩) q356 rfl
   have q762 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 19⟩) (⟨0, 1, 0⟩) (⟨0, 1, 19⟩) q124 rfl
   have q763 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q209 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 19⟩) q121)
   have q764 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q761 q762 q763
   have q765 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q757 q209
   have q766 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q121 (⟨1, 0, 39⟩) (⟨0, 1, 19⟩) (⟨0, 1, 39⟩) rfl
   let q767 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 39⟩) q121
   have q768 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q757 q209) q767
   have q769 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q765 q766 q768
   have q771 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q187 q767
   have q772 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q484 q209
   let q773 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q209 q484
   have q774 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q757 q773
   have q775 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q772 q774
   have q776 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q757 q773) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q187 q767)
   have q777 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q775 q771 q776
   have q778 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q223 q757
   have q779 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q780 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q484
   have q781 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q209 q484 q224 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q484 q779 q780
   have q782 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q484 q722
   let q783 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q484 q722
   have q784 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) q224 q722 q773 q484 q783 q781 q782
   let q785 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q757 q223
   have q786 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q785 q783
   have q787 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q778 q784 q786
   have q788 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q186 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q789 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q121 (⟨1, 0, 39⟩) (⟨0, 1, 39⟩) rfl
   have q790 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q733
   have q791 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q733 q126 q767 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q733 q789 q790
   have q792 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q733
   have q793 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q229 q740 q187 q767 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q733 q733 q788 q791 q792
   have q794 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q785 q783) q733
   have q795 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q787 q793 q794
   have q797 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q297 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q798 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q799 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q757 q223 q298 q207 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q797 q798 q220
   have q800 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q305 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q801 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q245 (⟨0, 1, 7⟩) (⟨1, 0, 7⟩) rfl
   have q802 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q484 q722 q306 q307 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q800 q801 q220
   have q803 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q785 q783 q310 q311 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q799 q802 q220
   have q804 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q194 (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
   have q805 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q785 q783) q733 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q310 q311) q195 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q803 q804 q220
   have q870 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 5, 0⟩) (⟨1, 0, 0⟩) (⟨0, 5, 0⟩) q327 rfl
   have q871 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 5, 0⟩) (⟨0, 1, 0⟩) (⟨5, 0, 0⟩) q345 rfl
   have q872 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q457 q464
   have q873 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q13) q246 q244 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 5, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) q457 q464 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q457 q464) q870 q871 q872
   have q875 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q170
   have q876 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q875
   have q877 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q876 rfl
   have q878 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q284
   have q879 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q878
   have q880 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q879 rfl
   have q881 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q207 q306
   let q882 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q170
   have q883 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q13) q882 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q284) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q190) q207 q306 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q207 q306) q877 q880 q881
   have q884 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q41 _ _ _ 1 q384
   have q885 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q884 rfl
   have q886 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q40 _ _ _ 1 q384
   have q887 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q886 rfl
   let q888 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q41 (nat_lit 1) q383
   let q889 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q888
   let q890 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q40 (nat_lit 1) q383
   let q891 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q890
   have q892 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q889 q891
   have q893 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q885 q887 q892
   have q894 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q891 q889) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q207 q306)
   have q895 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q893 q883 q894
   have q896 := Tropic.X.NF.mul _ _ _ q43 _ _ _ rfl q291 q411 q895
   have q901 := Tropic.X.G.upper q13 (XRTrop.residue z.G) q42 (XRTrop.val z.G q10) (@Eq.refl Bool true)
   have q905 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q13 q23)
   have q912 := fun (q897 : Tropic.Promo q13 true q31 q43) => have q900 := (fun (q898 : Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q897) q417
     (Tropic.Step.prod_right q13 q42 q27 q43 rfl q898) :); have q904 := (fun (q902 : Tropic.Good q13 false false q42) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q897) q417
     (Tropic.Step.prod_left q13 q42 q27 q43 rfl q902) :); have q906 := (Tropic.Mag.weak q13 q47 q23 (Scale.v z.G) q42 (Tropic.Pack.spot (Nat.pow 21 21)) (Tropic.spot_intro q13 q47 21 q42 21 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 21 0))
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q901 q904 q905 :); have q907 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 22 q43 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q897) q417 (Tropic.Mag.twoMark q13 q23) :); have q908 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q23 _ (@Tropic.Mag.ofMul q13 q47 q42 _ (Tropic.spot_intro q13 q47 21 q42 21 rfl rfl) q27 _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q43 _ (@Tropic.spot_intro q13 q47 22 q43 21 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q50 q31 q43 (Tropic.Step.promo_cmp _ _ _ _ q897) q417))) _ q907 :); have q909 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q13 q47 q23 _ q420 _ q443) _ (Tropic.Mag.plus _ _ _ _ q906 _ q908) :); have q910 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q900 _ q909 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q911 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q77) q910 :);
     (Tropic.Mag.finish _ _ q911 :)
   have q913 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) q325 rfl
   have q914 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q358 q500
   have q915 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q13) q207 q306 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) q358 q500 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q358 q500) q355 q913 q914
   have q916 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q890
   have q917 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q916 (@Eq.refl Bool true)
   have q918 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q888
   have q919 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨0, 1, 0⟩) (⟨40, 0, 0⟩) q918 (@Eq.refl Bool true)
   let q920 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q890
   let q921 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q888
   have q922 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q920 q921
   have q923 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q917 q919 q922
   have q924 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q358 q500) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q920 q921)
   have q925 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q915 q923 q924
   have q926 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q896 q912) q925
   have q927 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q165
   have q928 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q927
   have q929 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q928 rfl
   have q930 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q36 _ _ _ 1 q384
   have q931 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q930 rfl
   let q932 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q36 (nat_lit 1) q383
   let q933 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q932
   have q934 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q933 q187
   have q935 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q931 q929 q934
   have q936 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q889 q207
   have q937 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q885 q877 q936
   have q938 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q933 q207
   have q939 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q187 q889
   have q940 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q933 q207) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q187 q889)
   have q941 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q938 q939 q940
   have q942 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q935 q937 q941
   have q943 := Tropic.X.NF.mul _ _ _ q45 _ _ _ rfl q177 q411 q942
   have q948 := Tropic.X.G.upper q13 (XRTrop.residue z.G) q44 (XRTrop.val z.G (left d t (base p) x.lo - q9)) (@Eq.refl Bool true)
   have q958 := fun (q944 : Tropic.Promo q13 false q31 q45) => have q947 := (fun (q945 : Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q944) q417
     (Tropic.Step.prod_right q13 q44 q27 q45 rfl q945) :); have q951 := (fun (q949 : Tropic.Good q13 false false q44) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q944) q417
     (Tropic.Step.prod_left q13 q44 q27 q45 rfl q949) :); have q952 := (@Tropic.Mag.weak.{0} q13 q47 q23 (Scale.v z.G) q44 (Tropic.Pack.spot (Nat.pow 21 23)) (Tropic.spot_intro q13 q47 23 q44 21 rfl rfl) q16 (Tropic.Pack.spot
     (Nat.pow 21 0)) (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q948 q951 q905 :); have q953 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 24 q45 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q944) q417 (Tropic.Mag.twoMark q13 q23) :); have q954 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q23 _ (@Tropic.Mag.ofMul q13 q47 q44 _ (Tropic.spot_intro q13 q47 23 q44 21 rfl rfl) q27 _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q45 _ (@Tropic.spot_intro q13 q47 24 q45 21 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q50 q31 q45 (Tropic.Step.promo_cmp _ _ _ _ q944) q417))) _ q953 :); have q955 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q13 q47 q23 _ q420 _ q443) _ (Tropic.Mag.plus _ _ _ _ q952 _ q954) :); have q956 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q947 _ q955 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q957 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q77) q956 :);
     (Tropic.Mag.finish _ _ q957 :)
   have q959 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q932
   have q960 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q959 (@Eq.refl Bool true)
   let q961 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q932
   have q962 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q961 q322
   have q963 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q960 q320 q962
   have q964 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) q918 rfl
   let q965 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q888
   have q966 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q504 q965
   have q967 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q496 q964 q966
   have q968 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q961 q322) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q504 q965)
   have q969 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q963 q967 q968
   have q970 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q943 q958) q969
   have q971 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q206 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q972 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q961
   have q973 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q961 q322 q358 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q961 q971 q972
   have q974 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q961 q500
   have q975 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q13) q358 q500 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q961 q322) q961 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q961 q500) q973 q974
   have q976 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q920 q504
   have q977 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q888 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   let q978 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q920 q504
   have q979 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q978
   have q980 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q976 q977 q979
   have q981 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q961 q500) q978
   have q982 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q975 q980 q981
   have q983 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q457 q500
   let q984 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q500 q457
   have q985 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q961 q984
   have q986 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q983 q985
   have q987 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q464 q504
   let q988 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q504 q464
   have q989 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q920 q988
   have q990 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q987 q989
   have q991 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q961 q984) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q920 q988)
   have q992 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q986 q990 q991
   have q994 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q531 q532 q220
   have q995 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q920
   have q996 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q920 q988 q351 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q920 q994 q995
   have q997 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q321 q961
   have q998 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q521 q522 q520
   let q999 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q321 q961
   have q1000 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q999 q359
   have q1001 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q997 q998 q1000
   have q1002 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q999 q359) q920
   have q1003 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1001 q996 q1002
   have q1005 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q13) q474
   have q1006 := @Cash.Proof.preR _ (Tropic.X.NF.setup q13) q26 _ _ _ 1 q1005
   have q1007 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q1006 rfl
   have q1008 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q306 q747
   let q1009 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q306 q747
   have q1010 := @Cash.Proof.mulL (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q284) q475 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q190) q306 q747 q1009 q880 q1007 q1008
   have q1011 := @Cash.Proof.preL _ (Tropic.X.NF.setup q13) q38 _ _ _ 1 q384
   have q1012 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1011 rfl
   let q1013 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q38 (nat_lit 1) q383
   let q1014 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) q1013
   have q1015 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q891 q1014
   have q1016 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q887 q1012 q1015
   have q1017 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q891 q1014) q1009
   have q1018 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1016 q1010 q1017
   have q1019 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q930 rfl
   have q1020 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q928 rfl
   let q1021 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q932
   have q1022 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1021 q229
   have q1023 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1019 q1020 q1022
   have q1024 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1021 q1009
   have q1025 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q229 q1014
   let q1026 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1014 q229
   have q1027 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q891 q1026
   have q1028 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1025 q1027
   have q1029 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1021 q1009) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q891 q1026)
   have q1030 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1024 q1028 q1029
   have q1031 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1023 q1018 q1030
   have q1032 := Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q479 q411 q1031
   have q1034 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q475
   have q1035 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) _ (Tropic.Op.subRow q13 q38 q84) (Tropic.X.NF.atom q13 q38) rfl q1034
   have q1036 := Tropic.X.D.good _ true q38 false _ _ q1035 (Tropic.Op.maxY q13 q37 q84)
   have q1037 := Tropic.X.D.donePos _ _ _ _ q1036 (Tropic.X.NF.atom q13 q38)
   have q1040 := fun (q1038 : ¬Tropic.Good q13 true false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q13 true true q28) (Tropic.Op.ltNot q13 q84 q28) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q1038)
   let q1041 := Tropic.Op.mul q13 q38 q28
   have q1042 := Tropic.Step.prod_sign _ _ _ q1041 rfl _ _ q1037 (Classical.byContradiction q1040)
   have q1043 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q474 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1045 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q474 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1052 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q916 rfl
   have q1053 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q13) q1013
   have q1054 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q1053 (@Eq.refl Bool true)
   have q1055 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨1, 0, 0⟩) (⟨40, 0, 0⟩) q343 rfl
   let q1056 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q1013
   have q1057 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1056 q347
   have q1058 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1054 q1055 q1057
   let q1059 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) q890
   let q1060 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1056 q347
   have q1061 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1060
   have q1062 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1052 q1058 q1061
   have q1063 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) q959 rfl
   have q1064 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨40, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 40, 0⟩) q498 rfl
   have q1065 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q329 q567
   let q1066 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q329 q567
   have q1067 := @Cash.Proof.mulR (Hy ℝ) (Tropic.X.NF.setup q13) q306 q747 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨40, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) q329 q567 q1066 q326 q1064 q1065
   let q1068 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q932
   have q1069 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1068 q1066
   have q1070 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1063 q1067 q1069
   have q1071 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1068 q1066) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1060)
   have q1072 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ q1070 q1062 q1071
   have q1073 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q305 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q1074 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q500 q501 q329 q567 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q13)) q1073 q653 q220
   have q1075 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q1068
   have q1076 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q1068 q1066 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q500 q501) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q1068 q1074 q1075
   have q1077 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q186 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q1078 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q1056
   have q1079 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q1056 q347 q504 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q1056 q1077 q1078
   have q1080 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1056
   have q1081 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1060 q504 q1056 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1056) q1079 q1080
   have q1082 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1068 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1056)
   have q1083 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1076 q1081 q1082
   have q1085 := Tropic.X.NF.mul _ q38 q20 q46 _ _ _ rfl (Tropic.X.NF.atom q13 q38) (Tropic.X.NF.atom q13 q20) q1012
   have q1086 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q13) _ _ _ (⟨0, 40, 0⟩) (⟨1, 0, 0⟩) (⟨0, 40, 0⟩) q1053 rfl
   let q1087 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 40, 0⟩) q1013
   have q1089 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1087 q587
   have q1090 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q636 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1087 q587)
   have q1091 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1089 q1090
   have q1092 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q13) q1068 q602
   let q1093 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q602 q1068
   have q1094 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1093 q631
   have q1095 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1092 q1094
   have q1096 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q1013 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q1097 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) q1059
   have q1098 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1056 q1087 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q1059 q1096 q1097
   have q1099 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q587
   have q1100 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q1087 q587 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q1056) q1059 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q587) q1098 q1099
   have q1101 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1093 q631) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q587)
   have q1102 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1095 q1100 q1101
   have q1104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q932 (⟨40, 0, 0⟩) (⟨0, 40, 0⟩) rfl
   have q1105 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q321 q961 q602 q1068 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q13)) q600 q1104 q220
   have q1106 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) q999 q359 q1093 q631 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) (@Cash.Proof.z (Hy ℝ)
     (Tropic.X.NF.setup q13)) q1105 q652 q220
   have q1107 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q890 (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
   have q1108 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q1059 q587 q920 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q587 q1107 q657
   have q1109 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q999 q359) q920 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q1093 q631) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q1059 q587) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q587 q587 q1106 q1108 q657
   have q1121 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q190 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q383 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1123 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1122 q407 q220
   have q1125 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q383)
   have q1126 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q407 q1125
   have q1128 := @Iff.mp _ (Tropic.Good q13 false false (Tropic.Op.sub q13 q14 q28)) (Tropic.Op.eqSub q13 q14 q28) (And.left (And.right (Ej_trigger 5)))
   have q1129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1130 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))))
   have q1131 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1129 q1130
   have q1132 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q14 q28) (Tropic.X.NF.atom q13 q14) (Tropic.X.NF.atom q13 q28) q1131
   have q1133 := Tropic.X.D.good _ _ q28 _ _ _ q1132 (Tropic.Step.of_zero _ _ false q1128)
   have q1134 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) q383 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1135 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1134 q1130
   have q1136 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q13 q14 q20) (Tropic.X.NF.atom q13 q14) (Tropic.X.NF.atom q13 q20) q1135
   have q1137 := @Iff.mp _ (Tropic.Good q13 true true (Tropic.Op.sub q13 q14 q20)) (Tropic.Op.leSub q13 q14 q20) (@And.left _ _ (@Ej_trigger _))
   have q1138 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1139 := @Cash.Proof.both _ (Tropic.X.NF.setup q13) _ _ _ _ _ _ _ q1138 q1134 q220
   have q1140 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q28 _ _ _ q1136 q1137) q1139
   have q1141 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q408
   have q1142 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1138 q1141
   let q1143 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q13) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q13)))
   have q1144 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q13) q408 q1143
   have q1145 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q13) _ _ _ _ _ q1142 q1144
   have q1146 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q13) q1143
   have q1147 := @Cash.Proof.right0 (Hy ℝ) (Tropic.X.NF.setup q13) q408 q1143 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q13) (⟨0, 1, 0⟩) q383) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q13)) q1143 q1134 q1146
   have q1155 := fun (q1 : ¬q8 ≤ q10) => have q110 := (fun (q108 : Tropic.Good q13 false false q102) => have q109 := (@Iff.mpr (Scale.R.val q8 ≤ Scale.R.val q10) (Tropic.Good q13 true true q102) (Tropic.Op.leSub q13 q101 q42)
     (Tropic.Step.of_zero _ _ true q108) :); (q1 (Iff.mpr (@RTrop.le z.G q8 q10) q109) :) :); have q116 := (fun (q114 : ¬Tropic.Good q13 true false q102) => q1 (@Iff.mpr _ _ (@RTrop.le z.G q8 q10) (@Iff.mpr _ _
     (Tropic.Op.leSub q13 q101 q42) (@Tropic.Step.sign_cover q13 q102 q114))) :); have q1119 := (fun (q85 : Tropic.Promo q13 true q28 q26) => have q107 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q85) q106 :);
     have q113 := (fun (q111 : ¬Tropic.Good q13 true false q26) => Tropic.Step.promo_sign _ _ _ _ q85 (Tropic.Step.sign_cover _ _ q111) :); have q117 := (Tropic.Step.prod_sign _ _ _ q103 rfl _ _ (Classical.byContradiction q113)
     (Classical.byContradiction q116) :); have q219 := (Tropic.Step.prod_sign _ _ _ q214 (@Eq.refl (Hy ℝ) q214) _ _ (Classical.byContradiction q113) q218 :); have q233 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q103 true _ _ q215 q219) q232 :); have q341 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q31 false _ _ q316 q117) q340 :); have q364 := (Tropic.X.D.scale _ _ _ _ _ _ _ _
     (@Tropic.X.D.good q13 _ q31 _ q214 _ q215 q219) q363 :); have q494 := (Tropic.Step.prod_sign _ _ q491 q492 rfl _ false (Classical.byContradiction q113) (Tropic.Op.maxX q13 q37 q84) :);
     have q495 := (Tropic.X.D.good q13 true q31 false q492 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q484 q486) q187) q493 q494 :); have q596 := (fun
     (q590 : ¬Tropic.Cmp q13 q50 q26 q266) => have q591 := (Tropic.X.D.small q13 false q26 false q266 q576 q577 q590 :); have q593 := (Tropic.X.D.scale q13 false q26 false 1 39 q576 q249 q591 q592 :);
     have q594 := (Tropic.X.D.donePos q13 false q26 q249 q593 (Tropic.X.NF.atom q13 q26) :); (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q85) q106 q594 :) :); have q597 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q596) q107 :); have q598 := (Tropic.Step.of_zero _ (Tropic.Op.mul q13 (Tropic.Op.sub q13 q573 q16) q122) true (Tropic.X.clearEq q13 q266 q267 q122 rfl q597) :); have q599 := (Tropic.X.D.good _ _ q31 _ _ _
     (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q582 rfl q589) q598 :); have q625 := (fun (q619 : ¬Tropic.Cmp q13 q50 q26 q152) => have q620 := (Tropic.X.D.small q13 false q26 false q152 q608 q609 q619 :);
     have q622 := (Tropic.X.D.scale q13 false q26 false 1 19 q608 q249 q620 q621 :); have q623 := (Tropic.X.D.donePos q13 false q26 q249 q622 (Tropic.X.NF.atom q13 q26) :); (Tropic.Step.cmp_link _ q50 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q85) q106 q623 :) :); have q626 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q625) q107 :); have q627 := (Tropic.Step.of_zero _ (Tropic.Op.mul q13 (Tropic.Op.sub q13 q605 q16) q122) false
     (Tropic.X.clearEq q13 q152 q153 q122 rfl q626) :); have q628 := (Tropic.X.D.good _ _ q31 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q613 rfl q618) q627 :); have q639 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q599 q603)
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q628 q633) q638 :); have q719 := (fun (q252 : Tropic.Promo q13 true q103 q35) => have q423 := (fun (q421 : Tropic.Good q13 false false q30) => Tropic.Step.cmp_link _ q50 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q252) (Tropic.Step.prod_nz _ q26 _ q103 rfl q107 q110) (Tropic.Step.prod_right q13 q26 q30 q35 rfl q421) :); have q424 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) dr) q423 :); have q452 := (fun (q413 : Tropic.Promo q13 false q31 q32) => have q419 := (fun (q414 : Tropic.Good q13 false false q27) =>
     Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q413) q417 (Tropic.Step.prod_right q13 q30 q27 q32 rfl q414) :); have q444 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q413) q417 (Tropic.Mag.twoMark q13 q23) :); have q445 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q413) q417 :);
     have q446 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (@Eq.refl (Hy ℝ) q32) q445 :);
     have q447 := (Tropic.Mag.ofUnit q13 q47 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))) q446 :);
     have q448 := (Tropic.Mag.plus _ _ _ _ q443 _ (Tropic.Mag.plus _ _ _ _ q447 _ q444) :); have q449 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q420 _ q424) _ q448 :); have q450 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q419 _ q449 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q451 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q72 q77) q450 :); (Tropic.Mag.finish _ _ q451 :) :); have q470 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q452) q469 :); have q517 := (Tropic.X.D.plus _ _ _ _ _ _ q470
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q495 q506) q516 :); have q539 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q341 q364 q379) q517 q538 :); have q554 := (fun (q540 : Tropic.Promo q13 true q31 q33) =>
     have q549 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q540) q417 (Tropic.Mag.twoMark q13 q86) :);
     have q550 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q86 _ (@Tropic.Mag.ofMul q13 q47 q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q20 _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q33 _
     (@Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q30 q20 q33 rfl q423 (Tropic.Step.cmp_z _ _ _ _ q59)))) _ q549 :); have q551 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q546 _ q547) _
     (Tropic.Mag.plus _ _ _ _ q548 _ q550) :); have q552 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) dr) q423 _ q551
     (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q552) :) :); have q564 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q557 q554) q563 :);
     have q662 := (fun (q254 : ¬Tropic.Cmp q13 q50 q31 q39) => have q568 := (Tropic.X.D.scale q13 true q31 true 40 0 q486 q567 (Tropic.X.D.small _ true _ true _ _ q565 q254) q566 :); have q649 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q564 q568 q571) q639 q648 :); have q660 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q539 q649 q659) (Tropic.X.NF.atom q13 q31) q601 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val z.G 0) q31) (¬Tropic.Good q13 true true q31) (Tropic.Op.ltNot q13 q84 q31) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) q660 :) :); have q664 := (fun (q253 : Tropic.Good q13 false false q38) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q662) q417 (Tropic.Step.prod_right q13 q26 q38 q39 rfl q253) :); have q665 := (Tropic.Mag.ofUnit _ _ q86 _ (@Tropic.Mag.negUnit q13 q47 _ (@Tropic.Mag.ofMul q13 q47 q26 _
     (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q35 _ (@Tropic.spot_intro q13 q47 18 q35 21 (@Eq.refl (Hy ℝ) q35) rfl) (@Eq.refl (Hy ℝ) q35) (@Tropic.Step.cmp_link q13 q50 q103 q35
     (Tropic.Step.promo_cmp _ _ _ _ q252) (Tropic.Step.prod_nz _ q26 _ q103 rfl q107 q110)))) :); have q666 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q546 _ q547) _ (Tropic.Mag.plus _ _ _ _ q548 _ q665) :);
     have q667 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q86 _ (@Tropic.Mag.ofMul q13 q47 q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q20 _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q33 _
     (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) (@Eq.refl (Hy ℝ) q33) (@Tropic.Step.prod_nz q13 q30 q20 q33 (@Eq.refl (Hy ℝ) q33) q423 (Tropic.Step.cmp_z _ _ _ _ q59)))) _ (@Tropic.Mag.ofUnit q13 q47 q86 _
     (@Tropic.Mag.ofMul q13 q47 q26 _ (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q38 _ (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) q39 _ (@Tropic.spot_intro q13 q47 20 q39 21 rfl rfl) rfl (@Tropic.Step.cmp_link q13 q50 q31 q39
     (Classical.byContradiction q662) q417))) :); have q668 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 20 q39 21 rfl rfl) (Classical.byContradiction q662) q417
     (Tropic.Mag.twoMark q13 q86) :); have q672 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q252) (Tropic.Step.prod_nz _ q26 _ q103 rfl q107 q110) :); have q692 := (Tropic.Mag.ofUnit _ _ q23 _
     (@Tropic.Mag.negUnit q13 q47 _ (@Tropic.Mag.ofMul q13 q47 q26 _ (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q35 _ (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) (@Eq.refl
     (Hy ℝ) q35) q672)) :); have q697 := (fun (q670 : Tropic.Promo q13 false q35 q32) => have q674 := (fun (q671 : Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q670) q672
     (Tropic.Step.prod_right q13 q30 q27 q32 rfl q671) :); have q693 := (Tropic.Mag.plus _ _ _ _ q692 _ (@Tropic.Mag.ofUnit q13 q47 q23 _ (@Tropic.Mag.ofMul q13 q47 q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q27 _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q32 _ (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (@Eq.refl (Hy ℝ) q32) (@Tropic.Step.cmp_link q13 q50 q35 q32 (Tropic.Step.promo_cmp _ _ _ _ q670) q672))) :);
     have q694 := (Tropic.Mag.plus _ _ _ _ q693 _ (@Tropic.Mag.plus q13 q47 q23 _ (@Tropic.Mag.weak q13 q47 q23 q50 q28 _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) q26 _ (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q85) q106 (Tropic.Mag.twoMark q13 q23)) _ (@Tropic.Mag.weak q13 q47 q23 q50 q35 _ (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) q32 _ (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q670) q672 (Tropic.Mag.twoMark q13 q23))) :); have q695 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q674 _
     (Tropic.Mag.plus _ _ _ _ q691 _ q694) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q696 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q77) q695 :); (Tropic.Mag.finish _ _ q696 :) :);
     have q713 := (fun (q669 : ¬Tropic.Promo q13 true q35 q33) => have q701 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q557 q669) q700 :); have q708 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q412 q697) q701 q707 :); have q712 := (Tropic.X.D.doneNeg q13 true q35 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q399 q389) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q246 q244) q708 q251 q711 :); (Tropic.Step.promo_sign _ _ _ _ q252 q712 :) :); have q714 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q713) :); have q715 := (Tropic.Mag.weak q13 q47 q86 q50 q35
     (Tropic.Pack.spot (Nat.pow 21 18)) (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) q33 (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) q714 q672 (Tropic.Mag.twoMark q13 q86) :);
     have q716 := (Tropic.Mag.plus _ _ _ _ q667 _ (Tropic.Mag.plus _ _ _ _ q668 _ q715) :); have q717 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) l) q664 _ (Tropic.Mag.plus _ _ _ _ q666 _ q716) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q717) :) :);
     have q725 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q251 q719) q724 :); have q745 := (Tropic.X.D.plus _ _ _ _ _ _ q127 (Tropic.X.D.plus _ _ _ _ _ _ q233 q725 q738) q744 :);
     have q754 := (Tropic.X.D.good _ _ q103 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q582 rfl q589) q598 :); have q760 := (Tropic.X.D.good _ _ q103 _ _ _ (Tropic.X.NF.mul _ _ _ _ _ _ _ rfl q613 rfl q618) q627 :);
     have q770 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q754 q759) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q760 q764) q769 :); have q807 := (fun (q100 : ¬Tropic.Cmp q13 q50 q103 q39) =>
     have q748 := (Tropic.X.D.negate q13 true q103 q486 q747 (Tropic.X.D.small _ true _ true _ _ q565 q100) q746 :); have q753 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q103 false _ _ q493 q494) q748 q752 :);
     have q796 := (Tropic.X.D.plus _ _ _ _ _ _ q745 (Tropic.X.D.plus _ _ _ _ _ _ q753 q770 q777) q795 :); have q806 := (Tropic.Step.sign_zero _ _ q117 (Tropic.X.D.doneNeg _ _ _ _ _ q796 q316 q805) :);
     (Tropic.Step.prod_nz _ q26 _ _ rfl q107 q110 q806 :) :); have q809 := (fun (q99 : Tropic.Good q13 false false q38) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q807) (Tropic.Step.prod_nz _ q26 _ q103 rfl q107 q110)
     (Tropic.Step.prod_right q13 q26 q38 q39 rfl q99) :); have q869 := (fun (q811 : Tropic.Promo q13 true q31 q35) => have q814 := (Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q811) q417 :);
     have q817 := (Tropic.Mag.ofUnit _ _ q23 _ (@Tropic.Mag.negUnit q13 q47 _ (@Tropic.Mag.ofMul q13 q47 q26 _ (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q35 _
     (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) (@Eq.refl (Hy ℝ) q35) q814)) :); have q822 := (fun (q812 : Tropic.Promo q13 false q35 q32) => have q816 := (fun (q813 : Tropic.Good q13 false false q27) => Tropic.Step.cmp_link _ q50 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q812) q814 (Tropic.Step.prod_right q13 q30 q27 q32 rfl q813) :); have q818 := (Tropic.Mag.plus _ _ _ _ q817 _ (@Tropic.Mag.ofUnit q13 q47 q23 _ (@Tropic.Mag.ofMul q13 q47 q30 _
     (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q27 _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q32 _ (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (@Eq.refl (Hy ℝ) q32) (@Tropic.Step.cmp_link q13 q50 q35 q32
     (Tropic.Step.promo_cmp _ _ _ _ q812) q814))) :); have q819 := (Tropic.Mag.plus _ _ _ _ q818 _ (@Tropic.Mag.plus q13 q47 q23 _ (@Tropic.Mag.weak q13 q47 q23 q50 q28 _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) q26 _
     (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q85) q106 (Tropic.Mag.twoMark q13 q23)) _ (@Tropic.Mag.weak q13 q47 q23 q50 q35 _ (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) q32 _
     (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q812) q814 (Tropic.Mag.twoMark q13 q23))) :); have q820 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q816 _ (Tropic.Mag.plus _ _ _ _ q691 _ q819) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q821 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q72 q77) q820 :); (Tropic.Mag.finish _ _ q821 :) :); have q824 := (Tropic.Mag.ofUnit _ _ q86 _ (@Tropic.Mag.negUnit q13 q47 _ (@Tropic.Mag.ofMul q13 q47 q26 _
     (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q30 _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q35 _ (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) (@Eq.refl (Hy ℝ) q35) q814)) :); have q825 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q546 _ q547) _ (Tropic.Mag.plus _ _ _ _ q548 _ q824) :); have q828 := (fun (q826 : Tropic.Good q13 false false q30) => Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q811) q417
     (Tropic.Step.prod_right q13 q26 q30 q35 rfl q826) :); have q829 := (Tropic.Step.prod_nz q13 q30 q20 q33 rfl q828 (Tropic.Step.cmp_z _ _ _ _ q59) :); have q830 := (Tropic.Mag.ofMul _ _ _ _
     (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) rfl q829 :); have q831 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q86 _ q830) _
     (@Tropic.Mag.ofUnit q13 q47 q86 _ (@Tropic.Mag.ofMul q13 q47 q26 _ (@Tropic.spot_intro q13 q47 17 q26 21 rfl rfl) q38 _ (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) q39 _ (Tropic.spot_intro q13 q47 20 q39 21 rfl rfl) rfl
     (@Tropic.Step.cmp_link q13 q50 q103 q39 (Classical.byContradiction q807) (Tropic.Step.prod_nz _ q26 _ q103 rfl q107 q110)))) :); have q837 := (Tropic.Mag.strong _ _ q23 _ _ _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) dr) q828 :); have q843 := (fun (q833 : Tropic.Promo q13 false q31 q32) => have q836 := (fun (q834 : Tropic.Good q13 false false q27) =>
     Tropic.Step.cmp_link _ q50 _ _ (Tropic.Step.promo_cmp _ _ _ _ q833) q417 (Tropic.Step.prod_right q13 q30 q27 q32 rfl q834) :); have q838 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q833) q417 (Tropic.Mag.twoMark q13 q23) :); have q839 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q23 _ (@Tropic.Mag.ofMul q13 q47 q30 _
     (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) q27 _ (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q32 _ (Tropic.spot_intro q13 q47 14 q32 21 rfl rfl) (@Eq.refl (Hy ℝ) q32) (@Tropic.Step.cmp_link q13 q50 q31 q32
     (Tropic.Step.promo_cmp _ _ _ _ q833) q417))) _ q838 :); have q840 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q420 _ q837) _ (Tropic.Mag.plus _ _ _ _ q443 _ q839) :); have q841 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 q836 _ q840 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q842 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q72 q77) q841 :); (Tropic.Mag.finish _ _ q842 :) :); have q844 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q843) q469 :); have q845 := (Tropic.X.D.plus _ _ _ _ _ _ q844
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q495 q506) q516 :); have q846 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q341 q364 q379) q845 q538 :); have q852 := (fun (q847 : Tropic.Promo q13 true q31 q33) =>
     have q848 := (Tropic.Mag.plus _ _ _ _ q548 _ (@Tropic.Mag.plus q13 q47 q86 _ (Tropic.Mag.ofUnit _ _ q86 _ q830) _ (@Tropic.Mag.weak q13 q47 q86 q50 q31 _ (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) q33 _
     (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) (@Tropic.Step.promo_cmp q13 q31 q33 _ q847) q417 (Tropic.Mag.twoMark q13 q86))) :); have q849 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q546 _ q547) _ q848 :);
     have q850 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 12 q30 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) dr) q828 _ q849 (@Tropic.checked q13 q47 _ 21 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q98 q850) :) :); have q853 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q557 q852) q563 :); have q859 := (fun
     (q832 : ¬Tropic.Cmp q13 q50 q31 q39) => have q854 := (Tropic.X.D.scale q13 true q31 true 40 0 q486 q567 (Tropic.X.D.small _ true _ true _ _ q565 q832) q566 :); have q855 := (Tropic.X.D.plus q13 true q31 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q13) q560 q561) q567 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q13) q560 q567) q561) q853 q854 q571 :); have q856 := (Tropic.X.D.plus _ _ _ _ _ _ q846
     (Tropic.X.D.plus _ _ _ _ _ _ q855 q639 q648) q659 :); have q857 := (Tropic.X.D.doneNeg _ _ _ _ _ q856 (Tropic.X.NF.atom q13 q31) q601 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q31)
     (¬Tropic.Good q13 true true q31) (Tropic.Op.ltNot q13 q84 q31) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) q857 :) :); have q860 := (Tropic.Mag.weak q13 q47 q86 q50 q31 (Tropic.Pack.spot (Nat.pow 21 13))
     (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) q39 (Tropic.Pack.spot (Nat.pow 21 20)) (Tropic.spot_intro q13 q47 20 q39 21 rfl rfl) (Classical.byContradiction q859) q417 (Tropic.Mag.twoMark q13 q86) :); have q865 := (fun
     (q823 : Tropic.Promo q13 true q35 q33) => have q861 := (Tropic.Mag.weak _ _ _ q50 _ _ (Tropic.spot_intro q13 q47 18 q35 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 15 q33 21 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q823) q814
     (Tropic.Mag.twoMark q13 q86) :); have q862 := (Tropic.Mag.plus _ _ _ _ q831 _ (Tropic.Mag.plus _ _ _ _ q860 _ q861) :); have q863 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) _ _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q809 _ (Tropic.Mag.plus _ _ _ _ q825 _ q862) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q98 q863) :) :); have q866 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q557 q865) q700 :); have q867 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q412 q822) q866 q707 :);
     (Tropic.Step.promo_sign _ _ _ _ q811 (Tropic.X.D.doneNeg _ _ _ _ _ q867 q251 q711) :) :); have q874 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q251 q869) q873 :); have q993 := (Tropic.X.D.plus _ _ _ _ _ _ q874
     (Tropic.X.D.plus _ _ _ _ _ _ q926 q970 q982) q992 :); have q1004 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q341 q364 q379) q993 q1003 :); have q1049 := (fun (q1033 : ¬Tropic.Good q13 false false q491) =>
     have q1044 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.good q13 _ q38 _ _ q475 q1035 (@Tropic.Step.of_zero q13 _ _ (@Tropic.Op.maxComp q13 q37 q84 q1033))) q1043 :); have q1046 := (Tropic.X.D.doneNeg _ _ _ _ _ q1044
     (Tropic.X.NF.atom q13 q38) q1045 :); have q1047 := (Tropic.Step.prod_sign _ _ _ q1041 rfl _ _ q1046 (Classical.byContradiction q1040) :); (Tropic.Step.prod_nz q13 q38 q28 q1041 (@Eq.refl (Hy ℝ) q1041) q809 q106
     (Tropic.Step.sign_zero _ _ q1042 q1047) :) :); have q1050 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl (Hy ℝ) (Tropic.Op.mul q13 q491 q27)) (Classical.byContradiction q1049) :); have q1051 := (Tropic.X.D.good _ _ q31 _ _ _ q1032
     (Tropic.Step.of_zero _ _ false q1050) :); have q1084 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q495 q506) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q1051 q1072) q1083 :); have q1112 := (fun
     (q810 : ¬Tropic.Promo q13 true q31 q46) => have q1088 := (Tropic.X.D.scale q13 true q31 true 40 0 q1014 q1087 (Tropic.X.D.lack _ _ _ _ _ q1085 q810) q1086 :); have q1103 := (Tropic.X.D.plus _ _ _ _ _ _ q1084
     (Tropic.X.D.plus _ _ _ _ _ _ q1088 q639 q1091) q1102 :); have q1110 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q1004 q1103 q1109) (Tropic.X.NF.atom q13 q31) q601 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val z.G 0) q31) (¬Tropic.Good q13 true true q31) (Tropic.Op.ltNot q13 q84 q31) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 m p))) q1110 :) :); have q1113 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q1112) :); have q1114 := (Tropic.Mag.weak q13 q47 q86 q50 q31 (Tropic.Pack.spot (Nat.pow 21 13)) (Tropic.spot_intro q13 q47 13 q31 21 rfl rfl) q46 (Tropic.Pack.spot (Nat.pow 21 25))
     (Tropic.spot_intro q13 q47 25 q46 21 rfl rfl) q1113 q417 (Tropic.Mag.twoMark q13 q86) :); have q1115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q13 q47 q86 _ (@Tropic.Mag.ofMul q13 q47 q38 _
     (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) q20 _ (Tropic.spot_intro q13 q47 3 q20 21 rfl rfl) q46 _ (@Tropic.spot_intro q13 q47 25 q46 21 rfl rfl) rfl (@Tropic.Step.prod_nz q13 q38 q20 q46 rfl q809
     (Tropic.Step.cmp_z _ _ _ _ q59)))) _ q1114 :); have q1116 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q546 _ q547) _ (Tropic.Mag.plus _ _ _ _ q548 _ q1115) :); have q1117 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 19 q38 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) l) q809 _ q1116 (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q98 q1117) :) :); have q1120 := (Tropic.X.D.lack q13 q28 true q26 q249 (Tropic.X.NF.atom q13 q26) q1119 :); have q1151 := (fun (q83 : ¬Tropic.Promo q13 true q28 q27) =>
     have q1124 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q411 q83) q1123 :); have q1127 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q1120 q1121) q1124 q1126 :);
     have q1148 := (Tropic.X.D.plus _ _ _ _ _ _ q1127 (Tropic.X.D.plus _ _ _ _ _ _ q1133 q1140 q1145) q1147 :); have q1149 := (Tropic.X.D.doneNeg _ _ _ _ _ q1148 (Tropic.X.NF.atom q13 q28) q1129 :); (@Iff.mp (0 < q28)
     (¬Tropic.Good q13 true true q28) (Tropic.Op.ltNot q13 q84 q28) (@And.left _ _ (@Q_large _)) q1149 :) :); have q1152 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q1151) :); have q1153 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) _ _ (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q82 (Tropic.Step.cmp_link _ q50 _ _ q1152 q106) _ (@Tropic.Mag.plus q13 q47 q23 _ (@Tropic.Mag.strong q13 q47 q23 q50 q16 _
     (Tropic.spot_intro q13 q47 0 q16 21 rfl rfl) q28 _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) q686 q19) _ (@Tropic.Mag.weak q13 q47 q23 q50 q28 _ (Tropic.spot_intro q13 q47 9 q28 21 rfl rfl) q27 _
     (Tropic.spot_intro q13 q47 8 q27 21 rfl rfl) q1152 q106 (Tropic.Mag.twoMark q13 q23))) (@Tropic.checked q13 q47 _ 21 rfl (@Eq.refl Bool true)) :); have q1154 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q72 q77) q1153 :);
     (Tropic.Mag.finish _ _ q1154 :)
   exact Classical.byContradiction q1155)

/-- Select an adjacent drop by telescoping. -/
theorem chain (t : ℕˢ → z.G.R) (x : ℕˢ → p.V.Sector)
    (a : ∀ j ≤ EjN 6, d.Anchored (t j) (x j)) (start : t 0 = 0 ∧ x 0 = ⊤)
    (bounds : ∀ j ≤ EjN 6, 0 ≤ t j ∧ t j ≤ 1/5)
    (step : ∀ j < EjN 6, 1/(20*tier z 6) ≤ t (j+1)-t j ∧ t (j+1)-t j ≤ 1/tier z 6)
    (late : 1/10 ≤ t (EjN 6))
    (lt_ : Legal t) (lx : Legal x) :
    Nonempty d.Band := by
  by_contra no
  apply (d.credit_late (a _ le_rfl).peak late (bounds _ le_rfl).2).not_ge
  rw [← start.1, ← start.2]
  apply Legal.ascend (f := fun j => d.credit (t j) (x j)) (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (legal_credit d J) (Plot.app (lt_ J) ‹Plot x_1›)) (Plot.app (lx J) ‹Plot x_1›)) (by 
                                                                         (set_option backward.isDefEq.respectTransparency false in
                                                                          rename_i qi1
                                                                          let q2 : (Hy ℝ) := hnatCast (EjN 6)
                                                                          have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 6) 50 rfl)
                                                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                          let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                          let q6 := Ej 6
                                                                          let q7 := Tropic.Step.one q5
                                                                          have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Ej 50) q7) (@Iff.refl _) q3
                                                                          have q9 := Tropic.Step.cmp_link q5 (Scale.v z.G) (Ej 50) q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                                          let q10 := Tropic.Step.cost q5 q6
                                                                          let q11 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q6) (Tropic.fork q5 2 (fun h => q10) (Tropic.fork q5 3
                                                                            (fun h => Ej 50) fun h => q2)) }
                                                                          let q12 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Ej 0) q6) (Scale.v z.G)
                                                                          have q13 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q12)
                                                                          have q14 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q13)
                                                                          have q15 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 6 rfl)
                                                                          have q16 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) q6 q7) (@Iff.refl _) q15
                                                                          let q17 := Tropic.Step.two q5
                                                                          have q18 := Tropic.Mag.weak q5 q11 q12 q17 q6 (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 9 2))
                                                                            (Tropic.spot_intro q5 q11 2 q10 9 rfl rfl) (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q16) (Tropic.Mag.twoMark q5 q12)
                                                                          have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 q7 9 rfl rfl))) _
                                                                            (Tropic.Mag.plus _ _ _ _ q14 _ q18)
                                                                          have q20 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                            (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                                          have q21 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q16 q9 _ q19 q20
                                                                          have q22 := Tropic.Mag.joinOut _ _ _ _ q21 (@Tropic.Mag.forceOut q5 q11 q12 q6 q7 _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _
                                                                            (@Tropic.spot_intro q5 q11 3 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q11 q12 _ _ _ (@Tropic.spot_intro q5 q11 3 _ 9 rfl rfl) q7 _
                                                                            (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.rightMark q5 q12 _ _ (Tropic.Mag.rootMark q5 q12)))
                                                                            (@Tropic.checked q5 q11 _ 9 rfl rfl))
                                                                          have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl)
                                                                          have q24 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q23) _ q14
                                                                          let q26 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                                          have q27 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          let q28 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 1 (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                                                          let q29 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q28
                                                                          have q30 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q29
                                                                          have q31 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q27 q30
                                                                          have q32 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q6) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 q6) q31
                                                                          have q33 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@EjN_cast _))
                                                                          have q34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                                                          let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q28
                                                                          have q37 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q5) q29 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q26) q36 (@Cash.Proof.leaf (Hy ℝ)
                                                                            (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) (@Cash.Proof.z (Hy ℝ)
                                                                            (Tropic.X.NF.setup q5)) q34 q27 q35
                                                                          have q38 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q32 q33) q37
                                                                          have q39 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q26 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                          have q41 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q36
                                                                          have q42 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q5) q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q26) (@Cash.Proof.leaf (Hy ℝ)
                                                                            (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q26) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q36 q27 q41
                                                                          have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                          have q52 := fun (q1 : ¬Scale.Mod z.G q2) => have q46 := (fun (q25 : ¬Tropic.Promo q5 true q2 q6) => have q40 := (Tropic.X.D.negate _ _ _ _ _
                                                                            (@Tropic.X.D.lack q5 q2 _ q6 _ (Tropic.X.NF.atom q5 q6) q25) q39 :); have q44 := (Tropic.X.D.doneNeg q5 true q2 q36 q29 (Tropic.X.D.plus _ _ _ _ _ _ q40 q38 q42)
                                                                            (Tropic.X.NF.atom q5 q2) q43 :); have q45 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 6)) q44 :); (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1 q45 :) :);
                                                                            have q47 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46) :); have q48 := (Tropic.Mag.weak _ _ _ q17 _ _
                                                                            (Tropic.spot_intro q5 q11 4 q2 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q6 9 rfl rfl) q47 (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q7 q1)
                                                                            (Tropic.Mag.twoMark q5 q12) :); have q49 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q18 _ q48) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                            (Tropic.spot_intro q5 q11 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q11 4 q2 9 rfl rfl) q1 q9 _ q49 (@Tropic.checked q5 q11 _ 9 rfl rfl) :);
                                                                            (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q22 q50) :)
                                                                          exact Classical.byContradiction q52))
  intro j h
  obtain ⟨l,r⟩ := bounds j h.le
  exact le_of_not_gt (fun c => no (d.select (a _ h.le)
    (a (j+1) (by (suffices q0 : ∀ (j capture : ℕ), j < capture → j + 1 ≤ capture from (by
                     set_option backward.isDefEq.respectTransparency false in
                     have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q21 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (EjN 6) q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 6) _ q4 q6 q5 :);
                       have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), q2 (q9.run i) < q4 (q9.run i)) => have q11 := (Transfer.Prog.models_push _
                       (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q11
                       (@Transfer.tr_std q9.stage ℕ 1) :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat j 1) _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j + 1) _ (fun i =>
                       q2 (q9.run i) + 1) (@Transfer.Prog.models_empty q9.stage) q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (EjN 6) _ (fun i => q4 (q9.run i)) q14 (Rep.reidx q5 q9) :);
                       have q16 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q15 :); have q18 := (fun (q17 : ShelfModel.Sample) => q0 _ _ (q10 q17) :); (Transfer.doneBase q9.stage _ (Transfer.finish _ _ q16 q18) :) :);
                       (Transfer.dischargeProof _ _ _ h _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q23 :)
                     exact Transfer.doneClose _ _ q25); clear j h l r c; intro j capture h); exact h)) ⟨l,r.trans (by norm_num)⟩ (step j h) c))

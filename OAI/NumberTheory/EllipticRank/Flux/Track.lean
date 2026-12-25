-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Vertical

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

namespace Band
variable {d} (b : d.Band)

namespace Port
variable {b} (w : b.Port) {A B : Wire}
attribute [local instance] wire_small

/-- Map from stock to its power for a Little wire. -/
abbrev Pointer (p : Job m) (A : Wire) := p.V ⟶ₕ p.V.pow A.ix

/-- Pointer is a move. -/
abbrev Passable {p : Job m} {A : Wire} (F : Pointer p A) :=
  Moves p.base (p.deck A.ix) F

/-- Stock endomorphism is a move. -/
abbrev Mobile {p : Job m} (f : p.V ⟶ₕ p.V) := Moves p.base p.base f

abbrev dot : cell.ix := std ()

/-- Identity pointer (using one-cell wire). -/
abbrev eye (p : Job m) : Pointer p cell := Hom.single (fun _ => p.V) dot
abbrev back (p : Job m) : p.V.pow cell.ix ⟶ₕ p.V := Hom.eval _ dot

theorem sight : Passable (eye p) := Moves.single ..

theorem back_eye : (back p).comp (eye p) = Hom.id p.V := by ext; (rename_i p4_1 p4_2; exact of_eq_true (Eq.trans (congr (congrArg Eq (Eq.trans (Hom.comp_apply (Hom.eval (fun x => p.V) dot) (Hom.single (fun x => p.V) dot) p4_2)
  (Hom.eval_single_self (id fun I => plot_fun fun J r x a => legal_auto p.V J)))) (Hom.id_apply p4_2)) (eq_self p4_2)))

/-- Activation observer. -/
abbrev scope (z : Input) [Regime z] : Obs z.G where
  q := activateScale
  le := by (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1
            have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
            let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
            have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 8) (Tropic.Step.one q4)) (@Iff.refl _) q2
            have q6 := Tropic.Step.cmp_link q4 (Scale.v activateScale) (Ej 8) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q5)
            have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v activateScale) fun h => Ej 50) }) 0 (Tropic.Step.one q4) 5 rfl rfl
            have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v activateScale) fun h => Ej 50) }) 1 (Scale.v activateScale) 5 rfl rfl
            have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v z.G) (Ej 8))
            have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v activateScale) fun h => Ej 50) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 5 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
            have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 50 rfl)
            have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 8) (Ej 50) (Tropic.Step.one q4)) (@Iff.refl _) q14
            have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
            have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v activateScale) fun h => Ej 50) }) 2 (Ej 50) 5 rfl rfl
            have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => Scale.v activateScale) fun h => Ej 50) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 5 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 2))))) 5 rfl rfl
            have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
            have q21 := fun (q1 : ¬activateScale ≤ z.G) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Scale.v activateScale) (Tropic.Step.one q4) q1 :); have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left (EjS_cmp 8)) q9
              (Tropic.Mag.rightMark _ _ _ _ q10) :); have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
            exact Classical.byContradiction q21)

instance scope_small (A : Wire) : (scope z).q.Small A.ix := A.small.mono (show compileScale ≤ activateScale by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
                                                                                                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                                                                have q5 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) (Tropic.Step.one q4)) (@Iff.refl _) q2
                                                                                                                have q6 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) (Tropic.Step.one q4) (@And.right _ _ (@EjS_cmp _))
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q5)
                                                                                                                have q7 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h =>
                                                                                                                  Scale.v compileScale) fun h => Ej 8) }) 0 (Tropic.Step.one q4) 5 rfl rfl
                                                                                                                have q8 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h =>
                                                                                                                  Scale.v compileScale) fun h => Ej 8) }) 1 (Scale.v compileScale) 5 rfl rfl
                                                                                                                have q10 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Scale.v activateScale) (Ej 5))
                                                                                                                have q12 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h =>
                                                                                                                  Scale.v compileScale) fun h => Ej 8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 5 1))))) 5 rfl rfl
                                                                                                                have q14 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 8 rfl)
                                                                                                                have q15 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 8) (Tropic.Step.one q4)) (@Iff.refl _) q14
                                                                                                                have q16 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 2 _ 5 rfl rfl) _ _ q7 (@And.right _ _ (@EjS_cmp _))
                                                                                                                  (Tropic.Step.cmp_z _ _ _ _ q15) (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                                                                                have q17 := Tropic.spot_intro q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h =>
                                                                                                                  Scale.v compileScale) fun h => Ej 8) }) 2 (Ej 8) 5 rfl rfl
                                                                                                                have q18 := Tropic.checked q4 ({ base := 5, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h =>
                                                                                                                  Scale.v compileScale) fun h => Ej 8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 2)) (Tropic.Pack.swap
                                                                                                                  (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                  (Nat.pow 5 2))))) 5 rfl rfl
                                                                                                                have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q17 q15 q6 _ q16 q18
                                                                                                                have q21 := fun (q1 : ¬compileScale ≤ activateScale) => have q9 := (Tropic.Step.cmp_z q4 (Scale.v activateScale)
                                                                                                                  (Scale.v compileScale) (Tropic.Step.one q4) q1 :); have q11 := (Tropic.Mag.weak _ _ _ _ _ _ q8 _ _ q7 (And.left
                                                                                                                  (EjS_cmp 5)) q9 (Tropic.Mag.rightMark _ _ _ _ q10) :);
                                                                                                                  have q13 := (Tropic.Mag.forceOut _ _ _ _ _ _ q7 _ _ q8 q1 q6 _ q11 q12 :);
                                                                                                                  (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q13 q19) :)
                                                                                                                exact Classical.byContradiction q21))

theorem spy {X : m.C.Obj} {U V : X.Sub} :
    U ⊆[scope z] V ↔ activateScale.Tiny (U.leak V).val := by
  rw [Sub.leAt_iff_vanish, Obs.vanish_iff]
  simp

variable {F : Pointer p A} {f : p.V ⟶ₕ p.V}
variable {u : p.V.Sector} {x : p.V.El (scope z)}

theorem guided (g : Guarded u) (h : Mobile f) :
    u.lo ⊆[scope z] f.preimage u.lo := by
  have e := g h
  rw [Sector.totalLeak_image, Sector.totalLeak, Sector.lo_preimage] at e
  rw [spy]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Scale.R.val (Sub.leak u.lo (Hom.preimage f u.lo))
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Scale.R.val (Sub.leak u.hi (Sector.preimage f u).hi)
   let q8 := Scale.R.val (Sub.leak u.lo (Hom.preimage f u.lo)) + q7
   let q10 := Tropic.Step.one q6
   let q11 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q3
   have q12 := @Scale.R.gap z.G 0 (Sub.leak u.lo (Hom.preimage f u.lo))
   let q15 := Scale.v activateScale
   have q17 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
   have q18 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) (Ej 8) q10) (@Iff.refl _) q17
   have q19 := Tropic.Step.cmp_link q6 q15 (Ej 8) q10 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q18)
   let q25 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q26 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q25
   let q27 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q7 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q28 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q27
   have q29 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q26 q28
   let q30 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) q26 q28
   have q31 := Tropic.X.NF.add q6 q3 q7 q8 q26 q28 q30 (@Eq.refl (Hy ℝ) q8) (Tropic.X.NF.atom q6 q3) (Tropic.X.NF.atom q6 q7) q29
   have q32 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q25 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q33 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q27 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q34 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q25
   let q36 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q27
   have q37 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q6) q26 q28 q35 q36 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q32 q33 q34
   have q39 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) q35
   have q40 := @Cash.Proof.right1 (Hy ℝ) (Tropic.X.NF.setup q6) q35 q36 q28 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q35 q33 q39
   have q41 := Tropic.X.D.good q6 true q3 false q7 q28 (Tropic.X.NF.atom q6 q7) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.leak_nonneg _ _ _ _ _ _))
   have q42 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q25 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q45 := Tropic.Step.zero q6
   have q46 := Tropic.X.NF.sub q6 q45 q3 q11 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6)) q26 q35 (Tropic.Op.subRow q6 q45 q3) rfl (Tropic.X.NF.atom q6 q3) q42
   have q48 := Tropic.X.D.good q6 true q11 false q3 q26 (Tropic.X.NF.atom q6 q3) (@Iff.mp _ _ (@RTrop.le _ _ _) (@Sub.leak_nonneg _ _ _ _ _ _))
   have q49 := Tropic.X.D.doneNeg q6 true q11 q26 q35 q48 q46 q32
   let q54 := Tropic.Step.two q6
   let q55 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q10) fun h => q3) }
   have q56 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q10 q8) (@Iff.refl _) e
   have q59 := Tropic.checked q6 q55 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q61 := fun (q1 : ¬Scale.Tiny activateScale q3) => have q16 := (fun (q14 : ¬Tropic.Cmp q6 q15 q10 q3) => q1 (@Iff.mpr _ _ (@Iff.refl _) q14) :); have q21 := (fun (q13 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q3) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 (@Iff.mp _ _ (@Tropic.Op.eqZero q6 q3) q13) :); have q22 := (Tropic.Op.impApp _ _ q12 (Iff.mpr (@Iff.refl _) q21) :); have q24 := (fun (q9 : ¬Tropic.Cmp q6
     (Scale.v z.G) q10 q11) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q11) (@Iff.refl _) q22 (@Iff.mpr _ _ (@Iff.refl _) q9) :); have q51 := (fun (q4 : ¬Tropic.Promo q6 true q3 q8) => have q38 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q6 q3 true q8 q30 q31 q4) q37 :); have q43 := (Tropic.X.D.doneNeg q6 true q3 q35 q26 (Tropic.X.D.plus _ _ _ _ _ _ q41 q38 q40) (Tropic.X.NF.atom q6 q3) q42 :); have q44 := (Tropic.X.D.good q6 true q11 true q3 q26
     (Tropic.X.NF.atom q6 q3) q43 :); have q47 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q44 q32) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q24) q19 (Tropic.Step.sign_zero _ _ q47 q49) :) :);
     have q52 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q51) :); have q53 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q16) q19 :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q6 q55 1 q10 7 rfl rfl) _ _ (Tropic.spot_intro q6 q55 2 q3 7 rfl rfl) (Classical.byContradiction q16) q19 (Tropic.Mag.rootMark q6 q15) :); have q58 := (Tropic.Mag.weak _ _ _ q54 _ _
     (Tropic.spot_intro q6 q55 2 q3 7 rfl rfl) _ _ (Tropic.spot_intro q6 q55 0 q8 7 rfl rfl) q52 q53 (Tropic.Mag.twoMark q6 q15) :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q55 0 q8 7 rfl rfl) _ _
     (Tropic.spot_intro q6 q55 1 q10 7 rfl rfl) q56 (Tropic.Step.cmp_link _ q54 _ _ q52 q53) _ (Tropic.Mag.plus _ _ _ _ q57 _ q58) q59 :); (Tropic.Mag.finish _ _ q60 :)
   exact Classical.byContradiction q61)

theorem safe (g : Guarded u) (h : Mobile f) (hx : x ∈ₕ u.lo) : f x ∈ₕ u.lo :=
  Hom.mem_preimage.mp (Sub.leAt_iff.mp (guided g h) hx)

/-- At activation observation, a passable pointer respects the low cut
  (into its power) for any guarded pair, e.g. north and south. -/
theorem travels (g : Guarded u) (h : Passable F) (hx : x ∈ₕ u.lo) :
    F x ∈ₕ u.lo.pow A.ix := by
  rw [Sub.pow,Sub.mem_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto p.V J) (hU := by exact fun I => plot_fun fun J r x a => legal_auto u.lo J)]
  exact fun i => by
    simpa using safe g ((Moves.eval p.base i).comp h) hx

theorem run_safe (a : Little.Arr A B) {V : p.V.Sub} {s : Obs z.G} {y : (p.V.pow A.ix).El s}
    (hy : y ∈ₕ V.pow A.ix) : run p a y ∈ₕ V.pow B.ix := by
  rw [← V.inc_range,← Hom.pow_range] at *
  obtain ⟨x,rfl⟩ := Hom.mem_range.mp hy
  rw [← Hom.comp_apply]
  unfold run Little.run
  rw [← Hom.actZ_natural, Hom.comp_apply]
  exact Hom.mem_range.mpr ⟨_,rfl⟩

/-- At activation observation, mobile endomorphism with tiny kernel
lands in the guarded low cut only on that cut (by dimension). -/
theorem return_of_ker (g : Guarded u) (h : Mobile f)
    (t : activateScale.Tiny f.ker.dim.val) (hx : f x ∈ₕ u.lo) : x ∈ₕ u.lo := by
  refine (Sub.leAt_iff (U := f.preimage u.lo)).mp ?_ (Hom.mem_preimage.mpr hx)
  have r := (f.image ⊤).dim_le_add_leak u.lo
  rw [Hom.leak_image,Sub.top_leak] at r
  change f.range.dim ≤ _ at r
  have k := spy.mp (guided g h)
  have l := (f.preimage u.lo).leak_nonneg u.lo
  rw [spy]
  rw [Sub.leak, inf_comm] at k
  rw [Sub.leak] at l ⊢
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := Input.instLightGMarks z
   let q3 := Hom.preimage f u.lo
   let q4 := Sub.dim q3
   let q5 := Sub.dim (q3 ⊓ u.lo)
   let q6 := Scale.R.val (q4 - q5)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := Scale.R.val q4
   let q12 := Scale.R.val q5
   let q13 := q11 - q12
   let q14 := Scale.R.val (Sub.dim (Hom.ker f))
   let q16 := Tropic.Step.one q9
   let q17 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q6
   let q20 := Scale.v activateScale
   have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 5) q16) (@Iff.refl _) q22
   have q24 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q16 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q23)
   let q30 := Scale.R.val (Sub.dim (Hom.range f))
   let q31 := Scale.R.val (Sub.dim u.lo)
   let q32 := dim p.V - q4
   let q33 := q31 + Scale.R.val q32
   let q34 := Scale.R.val (dim p.V)
   let q35 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q35 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q37 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q38 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q37
   have q39 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q38
   have q40 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q36 q39
   have q41 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q34 q11) (Tropic.X.NF.atom q9 q34) (Tropic.X.NF.atom q9 q11) q40
   let q42 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q43 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q42
   have q44 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q43 q38
   let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q35
   let q46 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q38 q43
   have q47 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q45 q46
   have q48 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q44 q47
   have q49 := Tropic.X.NF.add q9 q31 (q34 - q11) q33 q43 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q45 q38) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q45 q46) (@Eq.refl (Hy ℝ) q33) (Tropic.X.NF.atom q9 q31) q41 q48
   have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q35 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q51 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q52 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q51
   have q53 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q52
   have q54 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q50 q53
   have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q37 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q42 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q57 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   let q58 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q37
   have q59 := @Cash.Proof.both (Hy ℝ) (Tropic.X.NF.setup q9) q58 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q42) q38 q43 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q55 q56 q57
   have q60 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q52
   have q61 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q54 q59 q60
   have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q30 q33) (Tropic.X.NF.atom q9 q30) q49 q61
   have q63 := @Iff.mp (q30 ≤ Scale.R.val (Sub.dim u.lo + q32)) (Tropic.Good q9 true true (Tropic.Op.sub q9 q30 q33)) (Tropic.Op.leSub q9 q30 q33) (@Iff.mp _ _ (@RTrop.le _ _ _) r)
   have q64 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q65 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q50 q64 q57
   have q66 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q65 q59 q57
   have q67 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q62 q63) q66
   let q69 := q31 - Scale.R.val (Sub.dim (q3 ⊓ u.lo))
   let q72 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q14) fun h => q16) (Tropic.fork q9 2 (fun h => q13) fun h => q69) }
   have q73 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q16 q69) (@Iff.refl _) k
   have q76 := Tropic.checked q9 q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q79 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q43
   let q80 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   have q81 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q80 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q82 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q81 q79
   have q83 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q31 q12) (Tropic.X.NF.atom q9 q31) (Tropic.X.NF.atom q9 q12) q82
   let q84 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q80
   have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q42 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q87 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q86 q81 q57
   let q88 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q80
   have q89 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q88
   have q90 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q86 q89
   have q91 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q38 q88
   have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q90 q91
   have q93 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q51)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q38 q88)
   have q94 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q92 q93
   let q96 := q14 + q30
   have q97 := @Iff.mp (Scale.R.val (Sub.dim (Hom.ker f) + Sub.dim (Hom.range f)) = q34) (Tropic.Good q9 false false (Tropic.Op.sub q9 q96 q34)) (@Tropic.Op.eqSub q9 _ q34) (@Iff.mp _ _ (@RTrop.eq _ _ _)
     (@Hom.dim_ker_add_range _ _ _ _ _ f))
   let q98 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q99 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q98
   have q100 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q99 q52
   let q101 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q99 q52
   have q102 := Tropic.X.NF.add q9 q14 q30 q96 q99 q52 q101 (@Eq.refl (Hy ℝ) q96) (Tropic.X.NF.atom q9 q14) (Tropic.X.NF.atom q9 q30) q100
   have q103 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q101
   have q104 := @Cash.Proof.left1 (Hy ℝ) (Tropic.X.NF.setup q9) q101 q58 q38 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q101 q55 q103
   have q105 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q96 q34) q102 (Tropic.X.NF.atom q9 q34) q104
   have q106 := Tropic.X.D.good _ _ q13 _ _ _ q105 (Tropic.Step.of_zero _ _ false q97)
   have q108 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q110 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q52 q58
   have q111 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q112 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q111 q53
   have q113 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q112 q110
   have q114 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q37 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q115 := @Cash.Proof.left0 (Hy ℝ) (Tropic.X.NF.setup q9) q38 q88 q58 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) q88 q114 q89
   have q116 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q45 q88
   have q117 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q118 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q45
   have q119 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q117 q118
   have q120 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q119 q115 q116
   let q122 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q35
   have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q122
   have q124 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q81 q123
   have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q11 q12) (Tropic.X.NF.atom q9 q11) (Tropic.X.NF.atom q9 q12) q124
   have q126 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q127 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q36 q126 q57
   let q128 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q122 q84
   have q130 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q50 q81 q57
   have q133 := @Iff.mp _ (Tropic.Good q9 true false q13) (@RTrop.le _ _ _) l
   have q134 := Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.good _ _ q17 _ _ _ q125 q133) (@Tropic.X.NF.sub q9 _ q13 q17 _ q128 _ (@Tropic.Op.subRow q9 _ q13) rfl q125 q127) q130
   have q138 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q16 q14) (@Iff.refl _) t
   have q140 := Tropic.checked q9 q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q142 := fun (q1 : ¬Scale.Tiny activateScale q6) => have q21 := (fun (q19 : ¬Tropic.Cmp q9 q20 q16 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q19) :); have q26 := (fun (q18 : @Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val z.G 0) q6) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 (@Iff.mp _ _ (@Tropic.Op.eqZero q9 q13) q18) :); have q27 := (Tropic.Op.impApp _ _ (@Scale.R.gap _ _ _) (Iff.mpr (@Iff.refl _) q26) :); have q29 := (fun
     (q15 : ¬Tropic.Cmp q9 (Scale.v z.G) q16 q17) => @Iff.mp _ (¬¬Grow (Scale.v z.G) 1 q17) (@Iff.refl _) q27 (@Iff.mpr _ _ (@Iff.refl _) q15) :); have q70 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) q24 :);
     have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q72 1 q16 7 rfl rfl) _ _ (Tropic.spot_intro q9 q72 2 q13 7 rfl rfl) (Classical.byContradiction q21) q24 (Tropic.Mag.rootMark q9 q20) :); have q78 := (fun
     (q68 : Tropic.Promo q9 true q13 q69) => have q71 := (Tropic.Step.cmp_link _ q10 _ _ (Tropic.Step.promo_cmp _ _ _ _ q68) q70 :); have q75 := (Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q72 2 q13 7 rfl rfl) _ _
     (Tropic.spot_intro q9 q72 3 q69 7 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q68) q70 (Tropic.Mag.twoMark q9 q20) :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q72 3 q69 7 rfl rfl) _ _
     (Tropic.spot_intro q9 q72 1 q16 7 rfl rfl) q73 q71 _ (Tropic.Mag.plus _ _ _ _ q74 _ q75) q76 :); (Tropic.Mag.finish _ _ q77 :) :); have q85 := (Tropic.X.D.lack q9 q13 true q69 (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q9) q43 q84) q83 q78 :); have q95 := (Tropic.X.D.plus _ _ _ _ _ _ q67 (Tropic.X.D.negate _ _ _ _ _ q85 q87) q94 :); have q136 := (fun (q7 : ¬Tropic.Cmp q9 q10 q13 q14) =>
     have q107 := (Tropic.X.D.small q9 true q13 true q14 q99 (Tropic.X.NF.atom q9 q14) q7 :); have q109 := (Tropic.X.D.negate q9 true q13 q99 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q98) q107 q108 :);
     have q121 := (Tropic.X.D.plus _ _ _ _ _ _ q95 (Tropic.X.D.plus _ _ _ _ _ _ q109 q106 q113) q120 :); have q129 := (Tropic.X.D.good q9 true q17 true q13 q128 q125 (Tropic.X.D.doneNeg _ _ _ _ _ q121 q125 q127) :);
     have q131 := (Tropic.X.D.negate q9 true q17 q128 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q45 q88) q129 q130 :); have q132 := (Tropic.X.D.donePos _ _ _ _ q131 (@Tropic.X.NF.sub q9 _ q13 q17 _ q128 _
     (@Tropic.Op.subRow q9 _ q13) rfl q125 q127) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q29) q24 (Tropic.Step.sign_zero _ _ q132 q134) :) :); have q137 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q136) q70 :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q72 2 q13 7 rfl rfl) _ _ (Tropic.spot_intro q9 q72 0 q14 7 rfl rfl) (Classical.byContradiction q136) q70
     (Tropic.Mag.twoMark q9 q20) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q72 0 q14 7 rfl rfl) _ _ (Tropic.spot_intro q9 q72 1 q16 7 rfl rfl) q138 q137 _ (Tropic.Mag.plus _ _ _ _ q74 _ q139) q140 :);
     (Tropic.Mag.finish _ _ q141 :)
   exact Classical.byContradiction q142)

theorem sole (i : cell.ix) : i = dot := by
  change (i : fixed Unit) = std ()
  (suffices q0 : ∀ (i : Unit), i = () from (by
      set_option backward.isDefEq.respectTransparency false in
      have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Unit) (q3 : Rep q1 i q2) => have q4 := (Transfer.tr_eq _ _ _ _ _ _ q3 (@Transfer.tr_std q1 Unit ()) :); have q6 := (Transfer.finish _ _ q4 (fun
        (q5 : ShelfModel.Sample) => q0 (q2 q5)) :); (Transfer.doneBase q1 _ q6 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Unit) q7 :)
      exact Transfer.doneClose _ _ q9); clear i; intro i)
  rfl

theorem eye_back : (eye p).comp (back p) = Hom.id _ := by
  ext x i
  rw [sole i]
  exact of_eq_true
          (Eq.trans
            (congr
              (congrArg Eq
                (Eq.trans
                  (congrFun'
                    (congrArg El.eval
                      (Hom.comp_apply (Hom.single (fun x => p.V) dot) (Hom.eval (fun x => p.V) dot) x))
                    dot)
                  (Hom.eval_single_self (id fun I => plot_fun fun J r x a => legal_auto p.V J))))
              (congrFun' (congrArg El.eval (Hom.id_apply x)) dot))
            (eq_self (El.eval x dot)))

variable (b)

/-- Track of a passable pointer. A tight pair coding the range:
at activation observation, track low is the image of north low modulo
powered south low (`direct`, `unpack`). -/
def track (A : Wire) (F : Pointer p A) :=
  (b.n.image F ⊔ b.s.pow A.ix) ⊓ b.n.pow A.ix

theorem legal_track (A : Wire) : Legal (track b A) := by unfold track; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Sector.legal_inf J) (legal_auto (pow p.V A.ix) J)) (Plot.app (Plot.app (Plot.app
                                                           (Sector.legal_sup J) (legal_auto (pow p.V A.ix) J)) (Plot.app (Plot.app (Plot.app (Plot.app (Sector.legal_image J) (legal_auto p.V J)) (legal_auto (pow p.V A.ix) J)) a)
                                                           (legal_auto b.n J))) (legal_auto (Sector.pow b.s A.ix) J))) (legal_auto (Sector.pow b.n A.ix) J)

/-- Track is tight by splicing. -/
theorem treads (h : Passable F) : b.Tight (track b A F) := by
  refine ⟨le_inf le_sup_right (Sector.pow_mono b.le), inf_le_right, Crisp.inf ?_ b.tight_n.2.2⟩
  have s : Moves (p.deck cell.ix) (p.deck A.ix) (F.comp (back p)) :=
    h.comp (Moves.eval _ dot)
  have e : b.n.image F = (b.n.pow cell.ix).image (F.comp (back p)) := by
    (ext1; exacts [of_eq_true (Eq.trans (congrArg (Eq (Hom.image F b.n.lo)) (Eq.trans (Hom.image_comp F (Hom.eval (fun x => p.V) dot) (Sub.pi fun x => b.n.lo)) (congrArg (Hom.image F) (Hom.image_eval_pi (id fun I => plot_fun fun J r x a =>
       legal_auto p.V J) (id fun I => plot_fun fun J r x a => legal_auto b.n.lo J))))) (eq_self (Hom.image F b.n.lo))), of_eq_true (Eq.trans (congrArg (Eq (Hom.image F b.n.hi)) (Eq.trans (Hom.image_comp F (Hom.eval (fun x => p.V) dot)
       (Sub.pi fun x => b.n.hi)) (congrArg (Hom.image F) (Hom.image_eval_pi (id fun I => plot_fun fun J r x a => legal_auto p.V J) (id fun I => plot_fun fun J r x a => legal_auto b.n.hi J))))) (eq_self (Hom.image F b.n.hi)))])
  rw [e]
  exact ((b.splice s).crisp b.tight_n.2.2 b.tight_s.2.2).2

theorem direct (h : Passable F) (hx : x ∈ₕ b.n.lo) :
    F x ∈ₕ (track b A F).lo :=
  Sub.mem_inf.mpr ⟨Sub.mem_sup.mpr
    ⟨_,Hom.mem_image.mpr ⟨_,hx,rfl⟩, 0, Sub.zero_mem _,add_zero _⟩, travels b.guarded_n h hx⟩

theorem unpack {y : (p.V.pow A.ix).El (scope z)} (hy : y ∈ₕ (track b A F).lo) :
    ∃ x, x ∈ₕ b.n.lo ∧ ∃ u, u ∈ₕ b.s.lo.pow A.ix ∧ F x + u = y := by
  obtain ⟨_,h,hu⟩ := Sub.mem_sup.mp (Sub.mem_inf.mp hy).1
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp h
  exact ⟨x,hx,hu⟩

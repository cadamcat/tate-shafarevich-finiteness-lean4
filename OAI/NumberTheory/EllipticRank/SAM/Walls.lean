-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Ink
public import OAI.NumberTheory.RankCircuits.NSA.Step

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}
open Mask Flag IPred

namespace Mask
variable {A : NSA.Obj.{0}} (x : A ⟶ᵢ fixed ℕ)

/-- At height k, mask of cells with value ≥k. -/
def wall (k : ℕˢ) : IPred A := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Prop) (fun ρ a => (delta% (delta% ρ.1).2) ≤ (delta% ρ.2) a)
  (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) → ℕ) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
  (GermKit.U.standard Type) Transfer.Prog.empty A) k) x) (IPred A) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 k q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : NSA.Rep q1 A q4) =>
                                      have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                      (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1)
                                      (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℕ) (q11 : NSA.Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i))
                                      (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :);
                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ)) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _
                                      (fun i => Prop) q12 (@Transfer.tr_std q9.stage Type Prop) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ))
                                      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) k) x) (IPred A) (fun i =>
                                      ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩, q10 i⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                      (@Transfer.tr_std q1 (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                    exact Transfer.doneClose _ _ q24))

@[simp] theorem mem_wall (a : A) (k) : a ∈ wall x k ↔ k ≤ x a := by (suffices q0 : ∀ {A : Type} (k : ℕ) (x : A → ℕ) (a : A), (fun a => k ≤ x a) a ↔ k ≤ x a from (by
                                                                        set_option backward.isDefEq.respectTransparency false in
                                                                        let q12 := Arr A (fixed ℕ)
                                                                        have q38 := fun (q16 : ShelfModel.Stage) => have q36 := (fun (q17 : ShelfModel.Sample → ℕ) (q18 : NSA.Rep q16 k q17) => have q34 := (fun
                                                                          (q19 : ShelfModel.Sample → Type) (q20 : NSA.Rep q16 A q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q19
                                                                          (@Transfer.Prog.models_empty q16) q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q21
                                                                          (@Transfer.tr_std q16 Type ℕ) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q33 := (fun (q24 : Reidx q16)
                                                                          (q25 : (i : ShelfModel.Sample) → q19 (q24.run i) → ℕ) (q26 : NSA.Rep q24.stage x q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                          (GermKit.U.standard Type) _ A _ (fun i => q19 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q20 q24) :); have q28 := (Transfer.Prog.models_push _
                                                                          (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q17 (q24.run i)) q27 (Rep.reidx q18 q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ρ.1.2 → ℕ) q12 _ x _ q25 q28 q26 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q27
                                                                          (@Transfer.tr_std q24.stage Type Prop) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :); have q32 := (@Transfer.Prog.fits q24.stage
                                                                          ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ)
                                                                          (fun ρ => ρ.1.2 → ℕ) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                          (GermKit.U.standard Type) Transfer.Prog.empty A) k) x) (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q19 (q24.run i)⟩, q17 (q24.run i)⟩, q25 i⟩) q29 q31 :);
                                                                          (Transfer.doneBase q24.stage _ q32 :) :); (Transfer.discharge _ _ q12 _ _ q23 q33 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16
                                                                          (Type 1) Type) q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type ℕ) q36 :)
                                                                        have q67 := fun (q1 : ShelfModel.Stage) => have q65 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          Type) (GermKit.U.standard Type) _ A _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                                          (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q63 := (fun
                                                                          (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 k q4) => have q62 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℕ)
                                                                          (q11 : NSA.Rep q9.stage x q10) => have q60 := (fun (q13 : Reidx q9.stage) (q14 : (i : ShelfModel.Sample) → q2 (q9.run (q13.run i))) (q15 : NSA.Rep q13.stage a q14) =>
                                                                          have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage)
                                                                          (Rep.reidx (Rep.reidx q3 q9) q13) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run (q13.run i))) q39 (Rep.reidx
                                                                          (Rep.reidx q5 q9) q13) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q12 _ x _ (fun i => q10 (q13.run i)) q40 (Rep.reidx q11 q13) :);
                                                                          have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q38) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                          (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q39 (@Transfer.tr_std q13.stage Type Prop) :); have q44 := (@Transfer.Prog.models_push q13.stage
                                                                          ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed Prop)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
                                                                          (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (fixed Prop)) (wall x k) (fun i =>
                                                                          ⟨⟨PUnit.unit, q2 (q9.run (q13.run i))⟩, Prop⟩) (fun i a => q4 (q9.run (q13.run i)) ≤ q10 (q13.run i) a) q43 q42 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ρ.1.1.2) A _ a _ q14 q44 q15 :); have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed Prop) (wall x k) a) _ q45 :);
                                                                          have q47 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval (wall x k) a) _ (fun i => q4 (q9.run (q13.run i)) ≤ q10 (q13.run i) (q14 i))
                                                                          (@Transfer.Prog.models_empty q13.stage) q46 :); have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                          ℕ) (fixed ℕ) _ k _ (fun i => q4 (q9.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q9) q13) :);
                                                                          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q39 (@Transfer.tr_std q13.stage Type ℕ) :);
                                                                          have q51 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ x _ (fun i => q10 (q13.run i)) q50 (Rep.reidx q11 q13) :);
                                                                          have q52 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q14 q51 q15 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A
                                                                          (fixed ℕ) x a) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q10 (q13.run i) (q14 i)) q49 q53 :);
                                                                          have q55 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q54 :); have q58 := (fun (q56 : ShelfModel.Sample) => @q0 (q2 (q9.run (q13.run q56))) (q4 (q9.run
                                                                          (q13.run q56))) (q10 (q13.run q56)) (q14 q56) :); have q59 := (Transfer.finish _ _ (Transfer.tr_iff (a ∈ wall x k) _ _ _ q48 q55) q58 :);
                                                                          (Transfer.doneBase q13.stage _ q59 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q3 q9) q60 :) :); (Transfer.discharge _ _ q12 _ _ q8 q62 :) :);
                                                                          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q65 :)
                                                                        exact Transfer.doneClose _ _ q67); clear A x mem_wall a k; intro A k x a); rfl
end Mask

theorem pair_tick (F X : V.Flag) (U : V.Sub) (a : ℝˢ) (m : G.Mod a)
    (h : ∀ t, a < t → t ≤ a+1 → X.cut t = U) :
    F.pair (X ⊓ V.const (ma := by (set_option backward.isDefEq.respectTransparency false in
                        let q2 := a + 1
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q8 := fun (q3 : Tropic.Good q5 false false q6) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                        let q10 := Tropic.Step.two q5
                        have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => a) }) 2 a 7 rfl rfl
                        have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => a) }) 0 q6 7 rfl rfl
                        have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => a) }) 1 q2 7 rfl rfl
                        have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (@Eq.refl (Hy ℝ) q2)
                        have q15 := Tropic.Lin.ofZero _ _ false q2 _ (Tropic.Lin.rzNeg _ _ _ q14)
                        have q25 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q6) (Tropic.fork q5 1 (fun h => q2) fun h => a) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                        have q27 := fun (q1 : ¬Scale.Mod G q2) => have q18 := (fun (q16 : Tropic.Cmp q5 q10 q2 q6) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 _ _ _ q6 _ q12 q2 _ q13 q1 q8 _
                          (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 q6 _ q12 q16 (@Tropic.Step.cmp_z q5 _ q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 _ _ 7 rfl rfl)) :); have q21 := (fun (q9 : ¬Tropic.Cmp q5 q10 q2 a) =>
                          have q19 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q12 q18) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q11 q9) :);
                          (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q15 _ q19) 0 (@Tropic.checked q5 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :) :);
                          have q22 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) :); have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 m q22 (Tropic.Mag.rootMark q5
                          (Scale.v G)) :); have q24 := (Tropic.Mag.plus _ _ _ _ q23 _ (@Tropic.Mag.weak q5 _ _ q10 q2 _ q13 a _ q11 (Classical.byContradiction q21) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q6 q1) (@Tropic.Mag.twoMark q5 _)) :);
                          have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q1 q8 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                        exact Classical.byContradiction q27)) (a+1)) - F.pair (X ⊓ V.const (ma := by (set_option backward.isDefEq.respectTransparency false in
                                                                                           exact m)) a) = F.moment U := by
  have p := Piece.integral_pulse a (a+1) m (m.add G.mod_one) (F.moment U)
  rw [Scale.res_add m G.mod_one] at p
  simp at p
  rw [←p,pair_comm F,pair_comm F,pair,pair]
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), moment F ((X ⊓ const V (a + 1) (pair_tick._proof_1 a m)).cut t) - moment F (cut 0 t) - (moment F ((X ⊓ const V a m).cut t) - moment F
     (cut 0 t)) = if a < t ∧ t ≤ a + 1 then moment F U else 0 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q5 := fun (q1 : Probe) => have q2 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q3 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q1 :); (Plot.app (Plot.app (@legal_moment G kx C q1) q2) q3 :)
      let q6 := a + 1
      have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
      let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
      let q11 := Tropic.Step.one q10
      have q13 := fun (q8 : Tropic.Good q10 false false q11) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q8)
      let q15 := Tropic.Step.two q10
      have q16 := Tropic.spot_intro q10 ({ base := 7, env := Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q6) fun h => a) }) 2 a 7 rfl rfl
      have q17 := Tropic.spot_intro q10 ({ base := 7, env := Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q6) fun h => a) }) 0 q11 7 rfl rfl
      have q18 := Tropic.spot_intro q10 ({ base := 7, env := Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q6) fun h => a) }) 1 q6 7 rfl rfl
      have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (@Eq.refl (Hy ℝ) q6)
      have q20 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q19)
      have q30 := Tropic.checked q10 ({ base := 7, env := Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q6) fun h => a) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
      have q32 := fun (q7 : ¬Scale.Mod G q6) => have q23 := (fun (q21 : Tropic.Cmp q10 q15 q6 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q10 _ _ _ q11 _ q17 q6 _ q18 q7 q13 _ (@Tropic.Mag.weak q10 _ _ q15 q6 _ q18 q11 _ q17 q21
        (@Tropic.Step.cmp_z q10 _ q6 q11 q7) (@Tropic.Mag.twoMark q10 _)) (@Tropic.checked q10 _ _ 7 rfl rfl)) :); have q26 := (fun (q14 : ¬Tropic.Cmp q10 q15 q6 a) => have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 7 0))
        (Tropic.Lin.ofSmall _ _ false _ false _ _ q17 q23) (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q14) :); (Tropic.Lin.finish _ _ _ _ false _ (@Tropic.spot_intro q10 _ 1 q6 7 rfl rfl) _
        (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q10 _ _ 7 rfl rfl) (Tropic.Step.cmp_z q10 (Scale.v G) q6 q11 q7) :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q26) (Tropic.Step.cmp_z q10
        (Scale.v G) q6 q11 q7) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q17 m q27 (Tropic.Mag.rootMark q10 (Scale.v G)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q10 _ _ q15 q6 _ q18 a _ q16
        (Classical.byContradiction q26) (Tropic.Step.cmp_z q10 (Scale.v G) q6 q11 q7) (@Tropic.Mag.twoMark q10 _)) :); have q31 := (Tropic.Mag.forceOut _ _ _ _ _ _ q17 _ _ q18 q7 q13 _ q29 q30 :); (Tropic.Mag.finish _ _ q31 :)
      have q33 := Classical.byContradiction q32
      let q34 := X ⊓ const V q6 q33
      have q35 := @congrArg _ (Scale.R G → Scale.R G) _ _ HSub.hSub (lift_layer q34 _ q5)
      have q36 := @Piece.integral_sub G (density q34 (moment F) q5) (density (X ⊓ const V a m) (moment F) q5)
      have q37 := Eq.trans (congr q35 (lift_layer (X ⊓ const V a m) _ q5)) (Eq.symm q36)
      have q38 := Scale.Mod.add m (Scale.mod_one G)
      let q39 := Piece.pulse a q6 m q38 (moment F U)
      have q40 := congrFun' (@congrArg _ (Scale.R G → Prop) _ _ Eq q37) (Piece.integral q39)
      have q43 := fun (q41 : NSA.Obj.El (fixed ℝ)) => have q42 := (@id (Piece.Layer.Rule.Goal Eq q41 ((density q34 (moment F) q5 - density (X ⊓ const V a m) (moment F) q5).val q41) (q39.val q41) = (moment F (q34.cut q41) - moment F
        (cut 0 q41) - (moment F ((X ⊓ const V a m).cut q41) - moment F (cut 0 q41)) = if a < q41 ∧ q41 ≤ q6 then moment F U else 0)) (@congrFun' _ Prop _ _ (@congrArg _ _ _ _ Eq (@Piece.sub_val G _ _ q41)) _) :); (Eq.mpr q42 (q0 q41) :)
      exact Eq.mpr (id q40) (Piece.Layer.both q43)); intro t)
  rw [cut_inf,cut_inf,cut_const,cut_const,sub_sub_sub_cancel_right]
  split_ifs with s e
    <;> simp
    <;> grind

variable {A : NSA.Obj.{0}} {s : Screen A V} {X : V.Flag}
namespace Screen.Paint
variable (F : V.Flag) (x : A ⟶ᵢ fixed ℕ) (n : ℕˢ) [G.Small (HFin n)]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem unit_wall (h : s.Paint (fun a => x a) X) (l : ∀ a, x a ≤ n) :
    F.pair X = Scale.sum (fun i : HFin n => F.moment (s.atSet (wall x (hval i+1)))) := by
  have m : G.Mod n := by simpa using G.small_mod (HFin n)
  have a := s.paint_const 0 G.mod_zero
  have b := s.paint_const n m
  let f (i : ℕˢ) := F.pair (X ⊓ V.const ((min i n : ℕˢ) : ℝˢ) (by
    (set_option backward.isDefEq.respectTransparency false in
     let q2 : (Hy ℝ) := hnatCast (min i n)
     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
     let q6 := Tropic.Step.two q5
     have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q8 := Tropic.Step.one q5
     have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
     have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
     have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
     have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :);
       (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
     have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
     have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
     let q21 : (Hy ℝ) := hnatCast n
     have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := Tropic.Op.aliasEq q5 q2 (min (hnatCast i) q21) (Cash.NSARules.nat_min i n)
     have q25 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
     have q26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 (@Eq.refl Bool true)
     have q27 := Tropic.X.NF.scale q5 (min (hnatCast i) q21) q2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) 0 1 0 0
       (@Eq.refl Bool true) q24 (Tropic.X.NF.atom q5 (min (hnatCast i) q21)) q26
     have q28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q28 q29
     have q31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 q21) q27 (Tropic.X.NF.atom q5 q21) q30
     have q32 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (min i n) n
     have q33 := @min_le_right (NSA.Obj.El (fixed ℕ)) instLinearOrderHy i n
     have q34 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 q21)) q32 q33
     have q35 := Tropic.X.D.good _ _ (Tropic.Op.sub q5 q21 (min (hnatCast i) q21)) _ _ _ q31 q34
     have q36 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
     have q37 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q38 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q28 q37 q36
     have q39 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     have q40 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q41 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q40 q39
     have q42 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q21 (min (hnatCast i) q21)) (Tropic.X.NF.atom q5 q21) (Tropic.X.NF.atom q5 (min (hnatCast i) q21)) q41
     have q43 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q35 q38) q42
     have q44 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (min (hnatCast i) q21) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q5))))
     have q45 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q28 q44
     have q50 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q21) }) 2 q21 7 rfl rfl
     have q51 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q21) }) 0 q8 7 rfl rfl
     have q54 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q21) }) 1 q2 7 rfl rfl
     have q55 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => q21) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 7 1)))))) 7 rfl rfl
     have q57 := fun (q1 : ¬Scale.Mod G q2) => have q48 := (fun (q20 : ¬Tropic.Cmp q5 q6 q2 q21) => have q22 := (Tropic.X.D.small q5 true q2 true q21 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
       (Tropic.X.NF.setup q5) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q21) q20 :); have q46 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q22 q23)
       (Tropic.X.D.good _ _ q2 _ _ _ q42 q43) q45 :); have q47 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (min i n)) (Tropic.X.D.doneNeg _ _ _ _ _ q46 q27 q40) :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q47 :) :);
       have q49 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q48) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q52 := (Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ q51 m q49 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
       have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) q21 _ q50 (Classical.byContradiction q48) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1)
       (@Tropic.Mag.twoMark q5 _)) :); have q56 := (Tropic.Mag.forceOut _ _ _ _ _ _ q51 _ _ q54 q1 q19 _ q53 q55 :); (Tropic.Mag.finish _ _ q56 :)
     exact Classical.byContradiction q57)))
  have lf : Legal f := by unfold f; (set_option backward.isDefEq.respectTransparency false in
                                     have q24 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q25 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q24 }
                                     let q26 := Tropic.Step.two q25
                                     have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     let q28 := Tropic.Step.one q25
                                     have q30 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))
                                     have q31 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q25) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q30 rfl
                                     let q32 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))
                                     let q33 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))
                                     have q34 := Tropic.X.NF.scale q25 q28 2 q32 q33 0 2 1 0 rfl (Tropic.Op.castRow q25 2) (Tropic.X.NF.one q25) q31
                                     have q37 := fun (q23 : ¬Tropic.Cmp q25 q26 2 q28) => have q29 := (Tropic.X.D.small _ false _ false q28 _ (Tropic.X.NF.one q25) q23 :); have q35 := (Tropic.X.D.donePos _ _ _ _
                                       (Tropic.X.D.scale _ _ _ _ _ _ _ _ q29 q31) q34 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q25 2) (Tropic.Step.of_zero _ _ true q35) :)
                                     have q40 := fun (q38 : Tropic.Good q25 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q25 2) (Tropic.Step.of_zero _ _ true q38)
                                     have q41 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q40
                                     let q43 : (Hy ℝ) := hnatCast n
                                     let q44 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))
                                     let q45 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) q44
                                     have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q53 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q61 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q25))
                                     have q65 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q25) q45
                                     let q77 := fun (h : ℕ) => q28
                                     let q78 := fun (h : ℕ) => q43
                                     have q130 := fun (q91 : NSA.Obj.El (fixed ℕ)) => have q95 := (Tropic.Op.aliasEq q25 (hnatCast (min q91 n)) (min (hnatCast q91) q43) (Cash.NSARules.nat_min q91 n) :); have q96 := (@Cash.Proof.epsL (Hy ℝ)
                                       (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))) :); have q97 := (@Cash.Proof.mLeaf _
                                       (Tropic.X.NF.setup q25) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q96 (@Eq.refl Bool true) :); have q98 := (Tropic.X.NF.scale q25 (min (hnatCast q91) q43) (hnatCast (min q91 n)) (@Cash.Proof.leaf
                                       (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) (@Cash.Proof.leaf
                                       (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) 0 1 0 0
                                       (@Eq.refl Bool true) q95 (Tropic.X.NF.atom q25 (min (hnatCast q91) q43)) q97 :); have q99 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩)
                                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) :); have q100 := (@Cash.Proof.left0 _
                                       (Tropic.X.NF.setup q25) _ _ _ _ _ q53 q99 :); have q101 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q25 (hnatCast (min q91 n)) q43) q98 (Tropic.X.NF.atom q25 q43) q100 :);
                                       have q102 := (Tropic.X.Map.weak q25 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (min q91 n) n :); have q103 := (@min_le_right (NSA.Obj.El (fixed ℕ)) instLinearOrderHy q91 n :);
                                       have q104 := (@Iff.mp _ (Tropic.Good q25 true true (Tropic.Op.sub q25 (hnatCast (min q91 n)) q43)) q102 q103 :); have q105 := (Tropic.X.D.good _ _ (Tropic.Op.sub q25 q43 (min
                                       (hnatCast q91) q43)) _ _ _ q101 q104 :); have q106 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1)
                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q107 := (@Cash.Proof.both _ (Tropic.X.NF.setup q25) _ _ _ _ _ _ _ q53 q106 q61 :);
                                       have q108 := (Tropic.Op.subRow q25 q43 (min (hnatCast q91) q43) :); have q109 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min
                                       (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q110 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q25) _ _ _ _ _ q109 q65 :);
                                       have q111 := (Tropic.X.NF.sub _ _ _ _ _ _ _ q108 (Tropic.X.NF.atom q25 q43) (Tropic.X.NF.atom q25 (min (hnatCast q91) q43)) q110 :); have q112 := (Tropic.X.D.donePos _ _ _ _
                                       (Tropic.X.D.negate _ _ _ _ _ q105 q107) q111 :); have q113 := (Tropic.X.D.good _ _ (hnatCast (min q91 n)) _ _ _ q111 q112 :); have q114 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q25)
                                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast q91) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) :);
                                       have q115 := (@Cash.Proof.right0 _ (Tropic.X.NF.setup q25) _ _ _ _ _ q53 q114 :); have q122 := (Tropic.spot_intro q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => hnatCast
                                       (min q91 n)) q78) }) 2 q43 7 rfl rfl :); have q123 := (Tropic.spot_intro q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => hnatCast (min q91 n)) q78) }) 0 q28 7 rfl rfl :);
                                       have q126 := (Tropic.spot_intro q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => hnatCast (min q91 n)) q78) }) 1 (hnatCast (min q91 n)) 7 rfl rfl :);
                                       have q127 := (Tropic.checked q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => hnatCast (min q91 n)) q78) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl :); have q129 := (fun (q92 : ¬Scale.Mod G (hnatCast (min q91 n))) =>
                                       have q119 := (fun (q93 : ¬Tropic.Cmp q25 q26 (hnatCast (min q91 n)) q43) => have q94 := (Tropic.X.D.small q25 true (hnatCast (min q91 n)) true q43 q45 (Tropic.X.NF.atom q25 q43) q93 :);
                                       have q116 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q94 q47) q113 q115 :); have q117 := (Tropic.Step.sign_zero q25 (hnatCast (min q91 n)) (trop_hnatCast (min q91 n))
                                       (Tropic.X.D.doneNeg _ _ _ _ _ q116 q98 q109) :); (Tropic.Step.cmp_z q25 (Scale.v G) (hnatCast (min q91 n)) q28 q92 q117 :) :); have q120 := (Tropic.Step.cmp_z q25 (Scale.v G) (hnatCast
                                       (min q91 n)) q28 q92 :); have q121 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q119) q120 :); have q124 := (Tropic.Mag.weak _ _ _ _ _ _ q122 _ _ q123 m q121 (Tropic.Mag.rootMark q25
                                       (Scale.v G)) :); have q125 := (Tropic.Mag.plus _ _ _ _ q124 _ (@Tropic.Mag.weak q25 _ _ q26 _ _ (@Tropic.spot_intro q25 _ 1 _ 7 rfl rfl) q43 _ q122 (Classical.byContradiction q119) q120
                                       (@Tropic.Mag.twoMark q25 _)) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ q123 _ _ q126 q92 q41 _ q125 q127 :); (Tropic.Mag.finish _ _ q128 :) :); (Classical.byContradiction q129 :)
                                     exact fun (q1 : Probe) => have q90 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (fixed ℕ)) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _
                                       (@Obj.instAllLegal G kx C) V q2 :); have q7 := (@legal_auto _ _ _ (@Flag.instAllLegal G kx C V) F q2 :); have q8 := (Plot.app (Plot.app (@legal_pair G kx C q2) q6) q7 :); have q9 := (@legal_auto _ _ _
                                       (@Flag.instAllLegal G kx C V) X q2 :); have q12 := (fun (q10 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast (min (q4 q10) n) :); have q13 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                       (Option Unit))) Transfer.Prog.empty q2 :); have q15 := (fun (q14 : NSA.Obj.El q2.obj) => @instMinHy._proof_1 ℕ instMinNat (q4 q14) n :); have q16 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                       (fixed ℕ)) n q2 :); have q17 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q5) q16 :); have q18 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13
                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q17) :); have q19 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_const G kx C q2) q6) (fun i => hnatCast (min (q4 i) n))
                                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q12 q18) :); have q87 : (∀ (q20 : NSA.Obj.El q2.obj), Scale.Mod G (hnatCast (min (q4 q20) n))) := (fun (q20 : NSA.Obj.El q2.obj) =>
                                       let q22 : (Hy ℝ) := hnatCast (min (q4 q20) n); have q48 := (Tropic.Op.aliasEq q25 q22 (min (hnatCast (q4 q20)) q43) (Cash.NSARules.nat_min (q4 q20) n) :); have q49 := (Tropic.X.NF.atom q25 (min
                                       (hnatCast (q4 q20)) q43) :); have q50 := (@Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q25))) :); have q51 := (@Cash.Proof.mLeaf _ (Tropic.X.NF.setup q25) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true) :); have q52 := (Tropic.X.NF.scale q25
                                       (min (hnatCast (q4 q20)) q43) q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q25)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q25)))) 0 1 0 0 (@Eq.refl Bool true) q48 q49 q51 :); have q54 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25) (⟨1, 0, 0⟩)
                                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) :); have q55 := (@Cash.Proof.left0 _
                                       (Tropic.X.NF.setup q25) _ _ _ _ _ q53 q54 :); have q56 := (Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q25 q22 q43) q52 (Tropic.X.NF.atom q25 q43) q55 :); have q57 := (Tropic.X.Map.weak q25
                                       (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (min (q4 q20) n) n :); have q58 := (@min_le_right (NSA.Obj.El (fixed ℕ)) instLinearOrderHy (q4 q20) n :); have q59 := (@Iff.mp _
                                       (Tropic.Good q25 true true (Tropic.Op.sub q25 q22 q43)) q57 q58 :); have q60 := (Tropic.X.D.good _ _ (Tropic.Op.sub q25 q43 (min (hnatCast (q4 q20)) q43)) _ _ _ q56 q59 :);
                                       have q62 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))
                                       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl :); have q63 := (@Cash.Proof.both _ (Tropic.X.NF.setup q25) _ _ _ _ _ _ _ q53 q62 q61 :); have q64 := (Tropic.Op.subRow q25 q43 (min (hnatCast (q4 q20)) q43) :);
                                       have q66 := (@Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))
                                       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl :); have q67 := (@Cash.Proof.left1 _ (Tropic.X.NF.setup q25) _ _ _ _ _ q66 q65 :); have q68 := (Tropic.X.NF.sub _ _ _ _ _ _ _ q64 (Tropic.X.NF.atom q25 q43) q49 q67 :);
                                       have q69 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q63) q68 :); have q70 := (@Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q25) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q25)
                                       (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q25) (min (hnatCast (q4 q20)) q43) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q25)))) :); have q71 := (@Cash.Proof.right0 _
                                       (Tropic.X.NF.setup q25) _ _ _ _ _ q53 q70 :); have q79 := (Tropic.spot_intro q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => q22) q78) }) 2 q43 7 rfl rfl :);
                                       have q80 := (Tropic.spot_intro q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => q22) q78) }) 0 q28 7 rfl rfl :); have q83 := (Tropic.spot_intro q25
                                       ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1 (fun h => q22) q78) }) 1 q22 7 rfl rfl :); have q84 := (Tropic.checked q25 ({ base := 7, env := Tropic.fork q25 0 q77 (Tropic.fork q25 1
                                       (fun h => q22) q78) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl :);
                                       have q86 := (fun (q21 : ¬Scale.Mod G q22) => have q75 := (fun (q42 : ¬Tropic.Cmp q25 q26 q22 q43) => have q46 := (Tropic.X.D.small q25 true q22 true q43 q45 (Tropic.X.NF.atom q25 q43) q42 :);
                                       have q72 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q46 q47) (Tropic.X.D.good _ _ q22 _ _ _ q68 q69) q71 :); have q73 := (Tropic.Step.sign_zero q25 q22 (trop_hnatCast (min
                                       (q4 q20) n)) (Tropic.X.D.doneNeg _ _ _ _ _ q72 q52 q66) :); (Tropic.Step.cmp_z q25 (Scale.v G) q22 q28 q21 q73 :) :); have q76 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q75)
                                       (Tropic.Step.cmp_z q25 (Scale.v G) q22 q28 q21) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q79 _ _ q80 m q76 (Tropic.Mag.rootMark q25 (Scale.v G)) :); have q82 := (Tropic.Mag.plus _ _ _ _ q81 _
                                       (@Tropic.Mag.weak q25 _ _ q26 q22 _ (@Tropic.spot_intro q25 _ 1 q22 7 rfl rfl) q43 _ q79 (Classical.byContradiction q75) (Tropic.Step.cmp_z q25 (Scale.v G) q22 q28 q21) (@Tropic.Mag.twoMark q25 _)) :);
                                       have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ q80 _ _ q83 q21 q41 _ q82 q84 :); (Tropic.Mag.finish _ _ q85 :) :); (Classical.byContradiction q86 :) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ q19 q87
                                       (@plot_proof q2 _ q87) :); have q89 := (Plot.app (Plot.app (Plot.app (@legal_inf G kx C q2) q6) q9) q88 :); (Plot.app q8 q89 :) :);
                                       (@plot_fun q1 (fun i => NSA.Obj.El (fixed ℕ)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (fixed ℕ)) (fun i x =>
                                          Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => pair F (X ⊓ const V (hnatCast (min i_1 n)) (q130 i_1))) q90 :))
  rw [show F.pair X = f n - f 0 by
    unfold f
    simp only [min_self,min_eq_left (show 0 ≤ n by (suffices q0 : ∀ (x19 : ℕ), @LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) x19 from (by
                                                       set_option backward.isDefEq.respectTransparency false in
                                                       have q11 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1)
                                                         (@Transfer.tr_std q1 ℕ 0) :); have q9 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 q4 q3 :);
                                                         have q6 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5 :); have q8 := (Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0 (q2 q7)) :);
                                                         (Transfer.doneBase q1 _ q8 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q9 :)
                                                       exact Transfer.doneClose _ _ q11); rename_i qc0; clear n qc0 unit_wall l m b f lf; intro n); omega),hnatCast_zero]
    rw [inf_of_le_left (h.mono b (fun a => hnatCast_le.mpr (l a))),
      inf_of_le_right (a.mono h (fun a => by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := fun (q1 : @Not (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (ieval x a)))) => q1 (Cash.NSARules.nat_nonneg (ieval x a))
                                              exact Classical.byContradiction q2))),const_zero,pair_zero,sub_zero],
    ←lf.sum_step n]
  (suffices q0 : ∀ (i : NSA.Obj.El (HFin n)), f (hval i + 1) - f (hval i) = moment F (s.atSet (wall x (hval i + 1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
      have q18 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El (HFin n)) (q3 : Plot q2) => have q6 := (fun (q4 : NSA.Obj.El q1.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q2 q4)) 1 :); have q7 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q1 :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @hval._proof_1 n (q2 q8) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty n) q1 :); have q12 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q11 q3 :); have q13 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval (q2 i)) q7
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); have q14 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q1 :); have q15 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q6 (Transfer.Prog.plot_push _ (fun ρ => ℕ) q13 q14) :);
        have q16 := (Plot.app (@Scale.legal_sub G q1) (Plot.app (lf q1) q15) :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ (lf q1) (fun i => hval (q2 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 q12) :); (Plot.app q16 q17 :)
      have q19 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => f
        (hval i + 1) - f (hval i)) q18
      have q20 := @Scale.small_hFinite _ _ qi1
      have q21 := @testable_sub _ (HFinset.pred (HFinset.univ (HFin n))) (@Scale.Small.testable _ _ qi1)
      have q22 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q21
      have q23 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ qi1)
      have q24 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => f (hval i + 1) - f (hval i)) q19
      have q57 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
      have q73 := fun (q25 : Probe) (q26 : NSA.Obj.El q25.obj → NSA.Obj.El (HFin n)) (q27 : Plot q26) => have q28 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q25 :); have q29 := (@legal_auto _ _ _
        (@Flag.instAllLegal G kx C V) F q25 :); have q30 := (Plot.app (Plot.app (@legal_moment G kx C q25) q28) q29 :); have q56 := (fun (q31 : NSA.Obj.El q25.obj) => have q55 := (fun (q32 : ShelfModel.Stage) => have q53 := (fun
        (q33 : ShelfModel.Sample → ℕ) (q34 : NSA.Rep q32 (hval (q26 q31) + 1) q33) => have q51 := (fun (q35 : ShelfModel.Sample → Type) (q36 : NSA.Rep q32 A q35) => have q37 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ q35 (@Transfer.Prog.models_empty q32) q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q37 (@Transfer.tr_std q32 Type ℕ) :);
        have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q38 :); have q49 := (fun (q40 : Reidx q32) (q41 : (i : ShelfModel.Sample) → q35 (q40.run i) → ℕ) (q42 : NSA.Rep q40.stage x q41) =>
        have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q35 (q40.run i)) (@Transfer.Prog.models_empty q40.stage) (Rep.reidx q36 q40) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ (hval (q26 q31) + 1) _ (fun i => q33 (q40.run i)) q43 (Rep.reidx q34 q40) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ)) _ x _ q41 q44 q42 :);
        have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Prop) _ (fun i => Prop) q43 (@Transfer.tr_std q40.stage Type Prop) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q46 :); have q48 := (@Transfer.Prog.fits q40.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ)
        (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (hval (q26 q31) + 1)) x)
        (IPred A) (fun i => ⟨⟨⟨PUnit.unit, q35 (q40.run i)⟩, q33 (q40.run i)⟩, q41 i⟩) q45 q47 :); (Transfer.doneBase q40.stage _ q48 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ q39 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q32 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 Type ℕ) q53 :) :); (Transfer.doneClose _ _ q55 :) :); have q58 := (@legal_auto _ _ _ q57
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) q25 :); have q61 := (fun (q59 : NSA.Obj.El q25.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q26 q59)) 1 :);
        have q62 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q25 :); have q64 := (fun (q63 : NSA.Obj.El q25.obj) => @hval._proof_1 n (q26 q63) :); have q65 := (@legal_auto _ _ _ q10
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) q25 :); have q66 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q65 q27 :); have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _ (fun i => hval
        (q26 i)) q62 (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q66) :); have q68 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ)) 1 q25 :); have q69 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q61 (Transfer.Prog.plot_push _ (fun ρ =>
        ℕ) q67 q68) :); have q70 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Arr A (fixed ℕ))) x q25 :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push _ (fun ρ => ℕ) q58 q69) q70 :);
        have q72 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_atSet G kx C A V s q25) (fun i => wall x (hval (q26 i) + 1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q71) :); (Plot.app q30 q72 :)
      have q74 := @legal_fun (NSA.Obj.El (HFin n)) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn (HFin n)) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => moment F
        (s.atSet (wall x (hval i + 1)))) q73
      have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El (HFin n)) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ (HFin n)))) (fun i => moment F (s.atSet (wall x (hval i + 1)))) q74
      have q76 := @instSupportCount (HFin n) (HFinset.univ (HFin n))
      have q77 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q22 q23 _ q76
      have q78 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ q24 q75 True.intro q0)); intro i
  have r : hval i ≤ n := by (suffices q0 : ∀ (n : ℕ) (i : Fin n), i.val ≤ n from (by
                                set_option backward.isDefEq.respectTransparency false in
                                have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                  (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q18 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i)))
                                  (q8 : NSA.Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :);
                                  have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :); have q12 := (Transfer.Prog.models_push _
                                  (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q12
                                  (Rep.reidx q3 q6) :); have q14 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q13 :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 (q6.run q15)) (q7 q15) :);
                                  (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q19 :)
                                exact Transfer.doneClose _ _ q21); rename_i qc0; clear n qc0 unit_wall l m b f lf i; intro n i); omega
  have p : G.Mod (hval i) := by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : (Hy ℝ) := hnatCast (hval i)
                                 have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                 let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                 let q6 := Tropic.Step.two q5
                                 have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let q8 := Tropic.Step.one q5
                                 have q10 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                 have q11 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
                                 have q12 := Tropic.X.NF.scale q5 q8 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩)
                                   (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q11
                                 have q15 := fun (q3 : ¬Tropic.Cmp q5 q6 2 q8) => have q9 := (Tropic.X.D.small _ false _ false q8 _ (Tropic.X.NF.one q5) q3 :); have q13 := (Tropic.X.D.donePos _ _ _ _
                                   (Tropic.X.D.scale _ _ _ _ _ _ _ _ q9 q11) q12 :); (Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q13) :)
                                 have q18 := fun (q16 : Tropic.Good q5 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.of_zero _ _ true q16)
                                 have q19 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q15) q18
                                 have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                   (⟨0, 1, 0⟩) rfl
                                 have q23 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                   (⟨1, 0, 0⟩) rfl
                                 have q24 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q5))))
                                 have q25 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q23 q24
                                 have q26 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q2 (hnatCast n)) (Tropic.X.NF.atom q5 q2) (Tropic.X.NF.atom q5 (hnatCast n)) q25
                                 have q27 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (hval i) n
                                 have q28 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast n))) q27 r
                                 have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q30 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                 have q31 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q29 q23 q30
                                 have q32 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q26 q28) q31
                                 have q33 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                   (Tropic.X.NF.setup q5))))
                                 have q34 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q23 q33
                                 have q36 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q41 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 2 (hnatCast n) 7 rfl rfl
                                 have q42 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 0 q8 7 rfl rfl
                                 have q45 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) 1 q2 7 rfl rfl
                                 have q46 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 0 (fun h => q8) (Tropic.fork q5 1 (fun h => q2) fun h => hnatCast n) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                 have q48 := fun (q1 : ¬Scale.Mod G q2) => have q39 := (fun (q20 : ¬Tropic.Cmp q5 q6 q2 (hnatCast n)) => have q21 := (Tropic.X.D.small q5 true q2 true (hnatCast n) (@Cash.Proof.leaf (Hy ℝ)
                                   (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) (hnatCast n) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 (hnatCast n)) q20 :);
                                   have q35 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q21 q22) q32 q34 :); have q37 := (Tropic.X.D.doneNeg _ _ _ _ _ q35 (Tropic.X.NF.atom q5 q2) q36 :);
                                   have q38 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (hval i)) q37 :); (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1 q38 :) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
                                   (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ q42 m q40 (Tropic.Mag.rootMark q5 (Scale.v G)) :);
                                   have q44 := (Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q5 _ _ q6 q2 _ (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) _ _ q41 (Classical.byContradiction q39) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q8 q1)
                                   (@Tropic.Mag.twoMark q5 _)) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ q42 _ _ q45 q1 q19 _ q44 q46 :); (Tropic.Mag.finish _ _ q47 :)
                                 exact Classical.byContradiction q48)
  unfold f
  simp only [min_eq_left r,min_eq_left (show hval i+1 ≤ n by (suffices q0 : ∀ (x22 : ℕ), ∀ (x23 : Fin x22), @LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x23.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) x22 from (by
                                                                 set_option backward.isDefEq.respectTransparency false in
                                                                 have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                   (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q21 := (fun (q6 : Reidx q1)
                                                                   (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : NSA.Rep q6.stage i q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                   (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q9 q8 :);
                                                                   have q11 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i =>
                                                                   (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q12
                                                                   (@Transfer.tr_std q6.stage ℕ 1) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q13 :);
                                                                   have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7 i).val + 1) (@Transfer.Prog.models_empty q6.stage) q14 :);
                                                                   have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) q15 (Rep.reidx q3 q6) :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                                                                   ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (fun (q18 : ShelfModel.Sample) => q0 (q2 (q6.run q18)) (q7 q18) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q17 q19) :) :);
                                                                   (Transfer.discharge _ _ (HFin n) _ _ q5 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                                                                 exact Transfer.doneClose _ _ q24); rename_i qc0; clear n qc0 unit_wall l m b f lf i r p; intro n i); omega),
    hnatCast_add,hnatCast_one]
  refine pair_tick _ _ _ _ p fun t lo hi => h.slice ?_
  simp; intro a
  (suffices q0 : ∀ (x26 : ℕ), ∀ (x27 : Fin x26), ∀ (x28 : ℝ), (Nat.cast x27.val < x28) → (x28 ≤ Nat.cast x27.val + 1) → ∀ {x31 : Type}, ∀ (x32 : x31 → ℕ), ∀ (x33 : x31), @Iff (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x27.val (@OfNat.ofNat ℕ
     (nat_lit 1) One.toOfNat1)) (x32 x33)) (x28 ≤ Nat.cast (x32 x33)) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q11 := fixed ℝ
      have q23 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hval i)) 1
      have q62 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval x a)
      have q83 := fun (q1 : ShelfModel.Stage) => have q81 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q80 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : NSA.Rep q6.stage i q7) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ q7 q12 q8 :);
        have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 i).val) (@Transfer.Prog.models_empty q6.stage) q14 :);
        have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (hval i)) _ (fun i => Nat.cast (q7 i).val)
        (@Transfer.Prog.models_empty q6.stage) q16 :); have q78 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : NSA.Rep q6.stage t q9) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ t _ q9 q17 q10 :);
        have q19 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q18 :); have q77 := (fun (q20 : Reidx q6.stage) (q21 : ∀ (i : ShelfModel.Sample), Nat.cast (q7 (q20.run i)).val < q9 (q20.run i)) =>
        have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ t _ (fun i => q9 (q20.run i)) (@Transfer.Prog.models_empty q20.stage) (Rep.reidx q10 q20) :); have q24 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _
        (@Transfer.Prog.models_push _ _ _ _ _ i _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ n _ _ (@Transfer.Prog.models_empty q20.stage) (@Rep.reidx _ _ _ n _ (Rep.reidx q3 q6) q20)) (@Rep.reidx _ _ _ i q7 q8 q20)) :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q20.run i)).val) (@Transfer.Prog.models_empty q20.stage) q24 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast (hval i)) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (hval i)) _ (fun i => Nat.cast (q7 (q20.run i)).val) (@Transfer.Prog.models_empty q20.stage) q26 :);
        have q28 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ 1 _ (fun i => 1) q27 (@Transfer.tr_std q20.stage ℝ 1) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (hval i) + 1) _ (fun i => Nat.cast (q7
        (q20.run i)).val + 1) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q28) :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q29 :); have q76 := (fun (q31 : Reidx q20.stage) (q32 : ∀ (i : ShelfModel.Sample), q9
        (q20.run (q31.run i)) ≤ Nat.cast (q7 (q20.run (q31.run i))).val + 1) => have q74 := (fun (q33 : ShelfModel.Sample → Type) (q34 : NSA.Rep q31.stage A q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ q33 (@Transfer.Prog.models_empty q31.stage) q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q35
        (@Transfer.tr_std q31.stage Type ℕ) :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q36 :); have q72 := (fun (q38 : Reidx q31.stage) (q39 : (i : ShelfModel.Sample) → q33 (q38.run i) → ℕ)
        (q40 : NSA.Rep q38.stage x q39) => have q44 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q20) q31) q38 :); have q60 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q20) q31) q38 :); have q70 := (fun (q41 : Reidx q38.stage)
        (q42 : (i : ShelfModel.Sample) → q33 (q38.run (q41.run i))) (q43 : NSA.Rep q41.stage a q42) => have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q20.run (q31.run (q38.run (q41.run i))))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q44 q41) :); have q46 := (Rep.reidx (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q7 q8 q20) q31) q38) q41 :); have q47 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2) (HFin n) _ i _ (fun i => q7 (q20.run (q31.run (q38.run (q41.run i))))) q45 q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n i) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hval i) _ (fun i => (q7 (q20.run (q31.run (q38.run (q41.run i))))).val) (@Transfer.Prog.models_empty q41.stage) q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q49
        (@Transfer.tr_std q41.stage ℕ 1) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i =>
        (q7 (q20.run (q31.run (q38.run (q41.run i))))).val + 1) (@Transfer.Prog.models_empty q41.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q33 (q38.run (q41.run i)))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx (Rep.reidx q34 q38) q41) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q53
        (@Transfer.tr_std q41.stage Type ℕ) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr A (fixed ℕ)) _ x _ (fun i => q39 (q41.run i)) q54 (Rep.reidx q40 q41) :); have q56 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) A _ a _ q42 q55 q43 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q39
        (q41.run i) (q42 i)) q52 q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ t _ (fun i => q9 (q20.run (q31.run (q38.run (q41.run i)))))
        (@Transfer.Prog.models_empty q41.stage) (Rep.reidx q60 q41) :); have q63 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q39 (q41.run i) (q42 i)) (@Transfer.Prog.models_empty q41.stage) q57 :);
        have q64 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q11 _ (hnatCast (ieval x a)) _ (fun i => Nat.cast (q39 (q41.run i) (q42 i))) q61 (Transfer.Prog.rep_read _ _ _ _ _ q62 _ q63) :); have q65 := (Transfer.Prog.tr_readProp _
        (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q64 :); have q68 := (fun (q66 : ShelfModel.Sample) => @q0 _ _ _ (q21 (q31.run (q38.run (q41.run q66)))) (q32 (q38.run (q41.run q66))) (q33 (q38.run (q41.run q66))) (q39 (q41.run q66)) (q42 q66) :);
        have q69 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q59 q65) q68 :); (Transfer.doneBase q41.stage _ q69 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q34 q38) q70 :) :); (Transfer.discharge _ _ (Arr A
        (fixed ℕ)) _ _ q37 q72 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q31.stage (Type 1) Type) q74 :) :); (Transfer.dischargeProof _ _ _ hi _ q30 q76 :) :); (Transfer.dischargeProof _ _ _ lo _ q19 q77 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q78 :) :); (Transfer.discharge _ _ (HFin n) _ _ q5 q80 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q81 :)
      exact Transfer.doneClose _ _ q83); rename_i qc1 qc0; clear A s x n qc1 unit_wall h l m qc0 b f lf i r p t lo hi a; intro n i t lo hi A x a)
  constructor
  · intro h; exact hi.trans (by exact_mod_cast h)
  exact fun h => Nat.cast_lt.mp (lo.trans_le h)

variable {u : ℝˢ}

/-- Pairing as discrete integral over walls. -/
theorem rise (h : s.Paint (fun a => u * x a) X) (l : ∀ a, x a ≤ n)
    (p : 0 ≤ u) (m : G.Mod u) :
    F.pair X =
    G.res u * Scale.sum (fun i : HFin n => F.moment (s.atSet (wall x (hval i+1)))) := by
  have k := s.paint_ink n x l 1 (by simpa using G.small_mod (HFin n)) G.mod_one
  simp only [one_mul] at k
  rw [←unit_wall F x n k l,h.eq (k.scale p m) (by simp),pair_comm F,scale_pair,pair_comm F,
    max_eq_left (show 0 ≤ G.res u by (set_option backward.isDefEq.respectTransparency false in
                                      have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                      let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                      let q5 := Scale.R.val (Scale.res G u)
                                      let q6 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q5
                                      let q7 : (Tropic.Basis q4) := { base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => u - q5) (Tropic.fork q4 1 (fun h => Tropic.Step.one q4) fun h => q6)) (Tropic.fork q4 3 (fun h => q5)
                                        (Tropic.fork q4 4 (fun h => u) fun h => Tropic.Step.zero q4)) }
                                      have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 4 u 9 rfl rfl) (Tropic.Op.subRow q4 u q5)
                                      have q9 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q4 q7 4 u 9 rfl rfl) p
                                      let q21 := Tropic.Step.two q4
                                      have q22 := Tropic.spot_intro q4 q7 1 (Tropic.Step.one q4) 9 rfl rfl
                                      have q24 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (@Scale.R.val G 0) q5))
                                      have q32 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v G) (Tropic.Step.one q4) (u - q5)) (@Iff.refl _) (Tropic.Op.impApp _ _ (@Scale.res_approx G u) m)
                                      have q36 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q4 q7 _ (@Tropic.Lin.radd q4 q7 q6 _ (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) q5 _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _
                                        (@Tropic.spot_intro q4 q7 5 _ 9 rfl rfl) (@Tropic.Op.subRow q4 _ q5)))
                                      have q37 := Tropic.spot_intro q4 q7 5 (Tropic.Step.zero q4) 9 rfl rfl
                                      have q45 := Tropic.checked q4 q7 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))))) 9 rfl rfl
                                      have q47 := fun (q1 : ¬0 ≤ Scale.res G u) => have q14 := (fun (q13 : Tropic.Good q4 true false q5) => q1 (@Iff.mpr _ _ (@RTrop.le G _ _) q13) :); have q16 := (fun (q2 : ¬Tropic.Promo q4 true q5
                                        (u - q5)) => have q10 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) q2 :); have q11 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9 4)) q9
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))) q10 :); have q12 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q8) _ q11 :); (Tropic.Lin.finish q4 q7 true q5 false
                                        (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro q4 _ 3 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 3)))
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) q12 0
                                        (@Tropic.checked q4 q7 _ 9 rfl rfl) q14 :) :); have q17 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q16) :); have q20 := (fun (q18 : Tropic.Good q4 false false q5) =>
                                        have q19 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0 (Scale.res G u)) (Tropic.Step.of_zero q4 q5 false q18) :); (q1 q19 :) :); have q28 := (fun (q25 : @Eq (NSA.Obj.El (fixed ℝ))
                                        (@Scale.R.val G 0) q5) => have q26 := (Tropic.Step.of_zero q4 q5 false (@Iff.mp _ _ (@Tropic.Op.eqZero q4 q5) q25) :); have q27 := (@Iff.mpr _ (Tropic.Good q4 true false q5) (@RTrop.le G 0
                                        (Scale.res G u)) q26 :); (q1 q27 :) :); have q29 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 (Scale.res G u)) (Iff.mpr q24 q28) :); have q31 := (fun (q23 : ¬Tropic.Cmp q4 (Scale.v G)
                                        (Tropic.Step.one q4) q6) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q6) (@Iff.refl _) q29 (@Iff.mpr _ _ (@Iff.refl _) q23) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ q22 _ _
                                        (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.rootMark q4 (Scale.v G)) :); have q34 := (Tropic.Mag.weak _ _ _ q21 _ _
                                        (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) q17 q20 (Tropic.Mag.twoMark q4 (Scale.v G)) :); have q40 := (Tropic.Step.cmp_link _ _ _ _
                                        (Classical.byContradiction q31) (Tropic.Step.cmp_z _ _ _ _ q32) :); have q42 := (fun (q35 : ¬Tropic.Cmp q4 q21 q6 q5) => have q38 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                        (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) q35 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ false q6 true _ _ q37 rfl)
                                        (Tropic.Pack.spot (Nat.pow 9 3)) q38 :); (Tropic.Lin.finish q4 q7 false q6 true (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q39) 0 (@Tropic.checked q4 q7 _ 9 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
                                        (Tropic.spot_intro q4 q7 2 q6 9 rfl rfl) _ _ (Tropic.spot_intro q4 q7 3 q5 9 rfl rfl) (Classical.byContradiction q42) q40 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                        have q44 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q34 _ q43) :); have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q7 0 (u - q5) 9 rfl rfl) _ _ q22 q32
                                        (Tropic.Step.cmp_link _ q21 _ _ q17 q20) _ q44 q45 :); (Tropic.Mag.finish _ _ q46 :)
                                      exact Classical.byContradiction q47))]

set_option maxHeartbeats 4000000 in
/-- Dual formula on negative side. -/
theorem fall (h : s.Paint (fun a => -u * x a) X) (l : ∀ a, x a ≤ n)
    (p : 0 ≤ u) (m : G.Mod u) :
    F.pair X = G.res u * Scale.sum (fun i : HFin n =>
      F.moment (s.atSet (¬ₚwall x (hval i+1))) - F.tr) := by
  have mn : G.Mod n := by simpa using G.small_mod (HFin n)
  let y : A ⟶ᵢ fixed ℕ := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × ((delta% (delta% ρ.1).2) → ℕ)) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℕ) (fun ρ a => (delta% (delta% ρ.1).2) - (delta% ρ.2) a)
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => (delta% (delta% ρ.1).2) → ℕ) (Arr A (fixed ℕ)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) n) x) (Arr A (fixed ℕ)) (by
                              (set_option backward.isDefEq.respectTransparency false in
                               have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q20 := (fun (q4 : ShelfModel.Sample → Type) (q5 : NSA.Rep q1 A q4) =>
                                 have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                 (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q18 := (fun (q9 : Reidx q1)
                                 (q10 : (i : ShelfModel.Sample) → q4 (q9.run i) → ℕ) (q11 : NSA.Rep q9.stage x q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q4 (q9.run i))
                                 (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q5 q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) q12 (Rep.reidx q3 q9) :);
                                 have q14 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ)) _ x _ q10 q13 q11 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
                                 (fun i => ℕ) q12 (@Transfer.tr_std q9.stage Type ℕ) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q15 :); have q17 := (@Transfer.Prog.fits q9.stage
                                 ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => ρ.1.2 - ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Arr A (fixed ℕ))
                                 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) n) x) (Arr A (fixed ℕ)) (fun i =>
                                 ⟨⟨⟨PUnit.unit, q4 (q9.run i)⟩, q2 (q9.run i)⟩, q10 i⟩) q14 q16 :); (Transfer.doneBase q9.stage _ q17 :) :); (Transfer.discharge _ _ (Arr A (fixed ℕ)) _ _ q8 q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                 (@Transfer.tr_std q1 (Type 1) Type) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :)
                               exact Transfer.doneClose _ _ q24))
  have k := rise F y n ((h.shift (u*n) (m.mul mn)).congr (by
    intro a; (suffices q0 : ∀ {A : Type} (x : A → ℕ) (n : ℕ), (∀ (a : A), x a ≤ n) → ∀ {u : ℝ} (a : A), -u * Nat.cast (x a) + u * Nat.cast n = u * Nat.cast ((fun a => n - x a) a) from (by
                 set_option backward.isDefEq.respectTransparency false in
                 let q10 := Arr A (fixed ℕ)
                 let q34 : (Hy ℝ) := hnatCast (ieval x a)
                 have q35 := @instAddHy._proof_1 ℝ Real.instAdd (-u * q34) (u * hnatCast n)
                 have q39 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval x a)
                 have q49 := @instMulHy._proof_1 ℝ Real.instMul u (hnatCast n)
                 have q54 := @instMulHy._proof_1 ℝ Real.instMul u (hnatCast (ieval y a))
                 have q55 := @hnatCast._proof_1 ℝ Real.instNatCast (ieval y a)
                 have q78 := fun (q56 : ShelfModel.Stage) => have q76 := (fun (q57 : ShelfModel.Sample → ℕ) (q58 : NSA.Rep q56 n q57) => have q74 := (fun (q59 : ShelfModel.Sample → Type) (q60 : NSA.Rep q56 A q59) =>
                   have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q59 (@Transfer.Prog.models_empty q56) q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                   (fixed ℕ) _ (fun i => ℕ) q61 (@Transfer.tr_std q56 Type ℕ) :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q73 := (fun (q64 : Reidx q56) (q65 : (i : ShelfModel.Sample) → q59
                   (q64.run i) → ℕ) (q66 : NSA.Rep q64.stage x q65) => have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q59 (q64.run i)) (@Transfer.Prog.models_empty q64.stage)
                   (Rep.reidx q60 q64) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q57 (q64.run i)) q67 (Rep.reidx q58 q64) :); have q69 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.2 → ℕ) q10 _ x _ q65 q68 q66 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q67 (@Transfer.tr_std q64.stage Type ℕ) :);
                   have q71 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q70 :); have q72 := (@Transfer.Prog.fits q64.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a =>
                   ρ.1.2 - ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) q10 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                   (GermKit.U.standard Type) Transfer.Prog.empty A) n) x) q10 (fun i => ⟨⟨⟨PUnit.unit, q59 (q64.run i)⟩, q57 (q64.run i)⟩, q65 i⟩) q69 q71 :); (Transfer.doneBase q64.stage _ q72 :) :);
                   (Transfer.discharge _ _ q10 _ _ q63 q73 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 (Type 1) Type) q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q56 Type ℕ) q76 :)
                 have q100 := fun (q1 : ShelfModel.Stage) => have q98 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
                   (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q4 (@Transfer.tr_std q1 Type ℕ) :);
                   have q6 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q97 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℕ) (q9 : NSA.Rep q7.stage x q8) => have q95 := (fun
                   (q11 : ShelfModel.Sample → ℕ) (q12 : NSA.Rep q7.stage n q11) => have q25 := (fun (q13 : NSA.Obj.El A) (q14 : Reidx q7.stage) (q15 : (i : ShelfModel.Sample) → q2 (q7.run (q14.run i))) (q16 : NSA.Rep q14.stage q13 q15) =>
                   have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q7) q14) :);
                   have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q17 (@Transfer.tr_std q14.stage Type ℕ) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                   ρ.1.2 → ρ.2) q10 _ x _ (fun i => q8 (q14.run i)) q18 (Rep.reidx q9 q14) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ q13 _ q15 q19 q16 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
                   (@ieval._proof_1 A (fixed ℕ) x q13) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x q13) _ (fun i => q8 (q14.run i) (q15 i)) (@Transfer.Prog.models_empty q14.stage) q21 :);
                   have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q14.run i)) q22 (Rep.reidx q12 q14) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q23 :) :);
                   have q26 := (@Transfer.tr_all q7.stage A (fun i => q2 (q7.run i)) (fun a => ieval x a ≤ n) (fun i a => q8 i a ≤ q11 i) (Rep.reidx q3 q7) q25 :); have q94 := (fun (q27 : Reidx q7.stage) (q28 : ∀ (i : ShelfModel.Sample)
                   (a : q2 (q7.run (q27.run i))), q8 (q27.run i) a ≤ q11 (q27.run i)) => have q92 := (fun (q29 : ShelfModel.Sample → ℝ) (q30 : NSA.Rep q27.stage u q29) => have q90 := (fun (q31 : Reidx q27.stage)
                   (q32 : (i : ShelfModel.Sample) → q2 (q7.run (q27.run (q31.run i)))) (q33 : NSA.Rep q31.stage a q32) => have q36 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ u _ (fun i => q29 (q31.run i))
                   (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q30 q31) :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg u) _ q36 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                   (fixed ℝ) _ (-u) _ (fun i => -q29 (q31.run i)) (@Transfer.Prog.models_empty q31.stage) q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q7.run (q27.run
                   (q31.run i)))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q27) q31) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i =>
                   ℕ) q40 (@Transfer.tr_std q31.stage Type ℕ) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ x _ (fun i => q8 (q27.run (q31.run i))) q41 (Rep.reidx (Rep.reidx q9 q27) q31) :);
                   have q43 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q32 q42 q33 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) x a) _ q43 :); have q45 := (Transfer.Prog.models_push _
                   (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q8 (q27.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q34 _ (fun i => Nat.cast
                   (q8 (q27.run (q31.run i)) (q32 i))) q38 (Transfer.Prog.rep_read _ _ _ _ _ q39 _ q45) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul (-u) q34) _ q46 :);
                   have q48 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (-u * q34) _ (fun i => -q29 (q31.run i) * Nat.cast (q8 (q27.run (q31.run i)) (q32 i))) (@Transfer.Prog.models_empty q31.stage) q47 :);
                   have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q11 (q27.run (q31.run i))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx (Rep.reidx q12 q27) q31) :);
                   have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q11 (q27.run
                   (q31.run i)))) q36 q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (u * hnatCast n) _ (fun i => q29 (q31.run i) * Nat.cast (q11 (q27.run (q31.run i)))) q48
                   (Transfer.Prog.rep_read _ _ _ _ _ q49 _ q52) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q78) _ (@Transfer.Prog.models_push _ _ _ q10 _ x _ _ (@Transfer.Prog.models_push _ _ _ _ _ n _ _ q40
                   (Rep.reidx (Rep.reidx q12 q27) q31)) (Rep.reidx (Rep.reidx q9 q27) q31)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q10 _ y _ (fun i a => q11 (q27.run (q31.run i)) - q8 (q27.run
                   (q31.run i)) a) q41 q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q32 q80 q33 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) y a) _ q81 :);
                   have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval y a) _ (fun i => q11 (q27.run (q31.run i)) - q8 (q27.run (q31.run i)) (q32 i)) (@Transfer.Prog.models_empty q31.stage) q82 :);
                   have q84 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (ieval y a)) _ (fun i => Nat.cast (q11 (q27.run (q31.run i)) - q8 (q27.run (q31.run i)) (q32 i))) q36
                   (Transfer.Prog.rep_read _ _ _ _ _ q55 _ q83) :); have q85 := (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q35 _ q53) (Transfer.Prog.rep_read _ _ _ _ _ q54 _ q84) :); have q88 := (fun
                   (q86 : ShelfModel.Sample) => @q0 _ _ _ (q28 (q31.run q86)) (q29 (q31.run q86)) (q32 q86) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q85 q88) :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                   (Rep.reidx q3 q7) q27) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type ℝ) q92 :) :); (Transfer.dischargeProof _ _ _ l _ q26 q94 :) :); (Transfer.dischargeFixed _ _ _ _ _
                   (@Transfer.tr_std q7.stage Type ℕ) q95 :) :); (Transfer.discharge _ _ q10 _ _ q6 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q98 :)
                 exact Transfer.doneClose _ _ q100); rename_i qc0; clear A s x n qc0 u fall h l p m mn y a; intro A x n l u a); rw [Nat.cast_sub (l a)]; ring))
    (by (suffices q0 : ∀ {A : Type} (n : ℕ) (x : A → ℕ) (a : A), (fun a => n - x a) a ≤ n from (by
            set_option backward.isDefEq.respectTransparency false in
            let q12 := Arr A (fixed ℕ)
            have q39 := fun (q17 : ShelfModel.Stage) => have q37 := (fun (q18 : ShelfModel.Sample → ℕ) (q19 : NSA.Rep q17 n q18) => have q35 := (fun (q20 : ShelfModel.Sample → Type) (q21 : NSA.Rep q17 A q20) =>
              have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q20 (@Transfer.Prog.models_empty q17) q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
              (fixed ℕ) _ (fun i => ℕ) q22 (@Transfer.tr_std q17 Type ℕ) :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q34 := (fun (q25 : Reidx q17) (q26 : (i : ShelfModel.Sample) → q20
              (q25.run i) → ℕ) (q27 : NSA.Rep q25.stage x q26) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q20 (q25.run i)) (@Transfer.Prog.models_empty q25.stage)
              (Rep.reidx q21 q25) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q18 (q25.run i)) q28 (Rep.reidx q19 q25) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
              ρ.1.2 → ℕ) q12 _ x _ q26 q29 q27 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q28 (@Transfer.tr_std q25.stage Type ℕ) :);
              have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q33 := (@Transfer.Prog.fits q25.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => ρ.1.2 - ρ.2 a)
              (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) q12 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
              (GermKit.U.standard Type) Transfer.Prog.empty A) n) x) q12 (fun i => ⟨⟨⟨PUnit.unit, q20 (q25.run i)⟩, q18 (q25.run i)⟩, q26 i⟩) q30 q32 :); (Transfer.doneBase q25.stage _ q33 :) :);
              (Transfer.discharge _ _ q12 _ _ q24 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 (Type 1) Type) q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q17 Type ℕ) q37 :)
            have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type) (q3 : NSA.Rep q1 A q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q2
              (@Transfer.Prog.models_empty q1) q3 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q6 (@Transfer.tr_std q1 Type ℕ) :); have q8 := (Transfer.Prog.rep_readType _
              (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q58 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : NSA.Rep q1 n q4) => have q57 := (fun (q9 : Reidx q1) (q10 : (i : ShelfModel.Sample) → q2 (q9.run i) → ℕ) (q11 : NSA.Rep q9.stage x q10) =>
              have q51 := (fun (q13 : NSA.Obj.El A) (q14 : Reidx q9.stage) (q15 : (i : ShelfModel.Sample) → q2 (q9.run (q14.run i))) (q16 : NSA.Rep q14.stage q13 q15) => have q40 := (Transfer.Prog.models_push _ (fun ρ => Type)
              (GermKit.U.standard Type) _ A _ (fun i => q2 (q9.run (q14.run i))) (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q9) q14) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i =>
              q4 (q9.run (q14.run i))) q40 (Rep.reidx (Rep.reidx q5 q9) q14) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q12 _ x _ (fun i => q10 (q14.run i)) q41 (Rep.reidx q11 q14) :);
              have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q40
              (@Transfer.tr_std q14.stage Type ℕ) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q12 _ y _ (fun i a => q4 (q9.run (q14.run i)) - q10 (q14.run i) a) q44 q43 :); have q46 := (Transfer.Prog.models_push _
              (fun ρ => ρ.1.1.2) A _ q13 _ q15 q45 q16 :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) y q13) _ q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval y q13) _
              (fun i => q4 (q9.run (q14.run i)) - q10 (q14.run i) (q15 i)) (@Transfer.Prog.models_empty q14.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q9.run (q14.run i))) q48
              (Rep.reidx (Rep.reidx q5 q9) q14) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q49 :) :); have q52 := (@Transfer.tr_all q9.stage A (fun i => q2 (q9.run i)) (fun a => ieval y a ≤ n) (fun i a => q4
              (q9.run i) - q10 i a ≤ q4 (q9.run i)) (Rep.reidx q3 q9) q51 :); have q55 := (fun (q53 : ShelfModel.Sample) => @q0 (q2 (q9.run q53)) (q4 (q9.run q53)) (q10 q53) :); (Transfer.doneBase q9.stage _
              (Transfer.finish _ _ q52 q55) :) :); (Transfer.discharge _ _ q12 _ _ q8 q57 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q58 :) :);
              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q60 :)
            exact Transfer.doneClose _ _ q62); rename_i qc0; clear A s x n qc0 fall h l mn y; intro A n x); simp) p m
  rw [pair_comm F,shift_pair,pair_comm _ F, Scale.res_mul m mn] at k
  let f : HFin n ⟶ᵢ HFin n := Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin (delta% ρ.2) → Fin (delta% ρ.2)) (fun ρ => Fin.rev) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (Arr (HFin n) (HFin n)) (by
                                  (set_option backward.isDefEq.respectTransparency false in
                                   have q12 := fun (q1 : ShelfModel.Stage) => have q10 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2
                                     (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                     (HFin n) _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 i)) q6 q5 :);
                                     have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :); have q9 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 → Fin ρ.2) (fun ρ => Fin.rev)
                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (Arr (HFin n) (HFin n)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q8 :); (Transfer.doneBase q1 _ q9 :) :);
                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q10 :)
                                   exact Transfer.doneClose _ _ q12))

  rw [Scale.sum_sub (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_moment J) (legal_auto V J)) (legal_auto F J)) (Plot.app (s.legal_atSet J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty A) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J)
    (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
    (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty n) J) a))) (legal_auto 1 J)))) (legal_auto x J))))))) (by exact fun I => plot_fun fun J r x a => legal_auto (tr F) J),Scale.sum_const,hcard_hFin,mul_sub,
    ←mul_assoc]

  rw [eq_sub_iff_add_eq,k]
  congr 1
  have hf : Function.Involutive (fun i => f i) := by intro; (suffices q0 : ∀ (n : ℕ) (x : Fin n), Fin.rev (Fin.rev x) = x from (by
                                                                set_option backward.isDefEq.respectTransparency false in
                                                                rename_i qi1
                                                                have q9 := @ieval._proof_1 (HFin n) (HFin n) f (ieval f qi1)
                                                                have q25 := fun (q14 : ShelfModel.Stage) => have q23 := (fun (q15 : ShelfModel.Sample → ℕ) (q16 : NSA.Rep q14 n q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ n _ q15 (@Transfer.Prog.models_empty q14) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q17 :);
                                                                  have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q15 i)) (@Transfer.Prog.models_empty q14) q18 :);
                                                                  have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q15 i)) q19 q18 :); have q21 := (Transfer.Prog.rep_readType _
                                                                  (fun ρ => ρ.1.2 → ρ.2) _ _ q20 :); have q22 := (@Transfer.Prog.fits q14 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 → Fin ρ.2) (fun ρ => Fin.rev)
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (Arr (HFin n) (HFin n)) (fun i => ⟨PUnit.unit, q15 i⟩) q17 q21 :);
                                                                  (Transfer.doneBase q14 _ q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q14 Type ℕ) q23 :)
                                                                have q38 := fun (q1 : ShelfModel.Stage) => have q36 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                  (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q35 := (fun (q6 : Reidx q1)
                                                                  (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : NSA.Rep q6.stage qi1 q7) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
                                                                  (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
                                                                  have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q11 :);
                                                                  have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q6.run i))) q12 q11 :);
                                                                  have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ q10 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n)
                                                                  (HFin n)) _ f _ (fun i => Fin.rev) q13 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ qi1 _ q7 q27 q8 :);
                                                                  have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n) (HFin n) f qi1) _ q28 :); have q30 := (@Transfer.Prog.models_push q6.stage
                                                                  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (HFin n) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr
                                                                  (HFin n) (HFin n)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                  (GermKit.U.standard Type) Transfer.Prog.empty (HFin n)) (HFin n)) f) (ieval f qi1) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q6.run i))⟩, Fin (q2 (q6.run i))⟩, Fin.rev⟩) (fun i =>
                                                                  Fin.rev (q7 i)) q27 q29 :); have q31 := (Transfer.tr_eq _ _ (ieval f (ieval f qi1)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q30) q8 :); have q33 := (fun
                                                                  (q32 : ShelfModel.Sample) => q0 (q2 (q6.run q32)) (q7 q32) :); (Transfer.doneBase q6.stage _ (Transfer.finish _ _ q31 q33) :) :); (Transfer.discharge _ _
                                                                  (HFin n) _ _ q5 q35 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q36 :)
                                                                exact Transfer.doneClose _ _ q38); rename_i qc1 qc0; clear n qc1 fall l mn y k f qc0; intro n _); simp
  apply Scale.sum_bij (fun i => f i) (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const f J) a) hf.bijective
    (by exact fun I => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (legal_moment J) (legal_auto V J)) (legal_auto F J)) (Plot.app (s.legal_atSet J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ =>
    ρ.1.2 → Prop) (fun ρ a => ¬ρ.2 a) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J)
    (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → Prop) (fun ρ a => ρ.1.2 ≤ ρ.2 a) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ)
    (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
    (fun ρ => ℕ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
    ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) J) a)))
    (legal_auto 1 J)))) (legal_auto x J)))))))
  intro i
  congr 2
  apply ipred_ext
  simp; intro a
  (suffices q0 : ∀ (x28 : ℕ), ∀ (x29 : Fin x28), ∀ {x30 : Type}, ∀ (x31 : x30 → ℕ), ∀ (x32 : x30), @Iff (@LE.le ℕ _ (@HAdd.hAdd ℕ ℕ ℕ _ x29.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)) ((fun a => x28 - x31 a) x32))
     (@LT.lt ℕ instDistribLatticeOfLinearOrder.toSemilatticeInf.toLT (x31 x32) (@HAdd.hAdd ℕ ℕ ℕ _ ((Fin.rev x29).val) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q17 := Arr A (fixed ℕ)
      have q50 := fun (q28 : ShelfModel.Stage) => have q48 := (fun (q29 : ShelfModel.Sample → ℕ) (q30 : NSA.Rep q28 n q29) => have q46 := (fun (q31 : ShelfModel.Sample → Type) (q32 : NSA.Rep q28 A q31) =>
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q31 (@Transfer.Prog.models_empty q28) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _
        (fun i => ℕ) q33 (@Transfer.tr_std q28 Type ℕ) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q34 :); have q45 := (fun (q36 : Reidx q28) (q37 : (i : ShelfModel.Sample) → q31 (q36.run i) → ℕ)
        (q38 : NSA.Rep q36.stage x q37) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q31 (q36.run i)) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx q32 q36) :);
        have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q29 (q36.run i)) q39 (Rep.reidx q30 q36) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q17 _ x _ q37 q40 q38 :);
        have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q39 (@Transfer.tr_std q36.stage Type ℕ) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :);
        have q44 := (@Transfer.Prog.fits q36.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × ℕ) × (ρ.1.2 → ℕ)) (fun ρ => ρ.1.1.2 → ℕ) (fun ρ a => ρ.1.2 - ρ.2 a) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × ℕ) (fun ρ => ρ.1.2 → ℕ) q17
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) n) x) q17 (fun i => ⟨⟨⟨PUnit.unit, q31 (q36.run i)⟩, q29
        (q36.run i)⟩, q37 i⟩) q41 q43 :); (Transfer.doneBase q36.stage _ q44 :) :); (Transfer.discharge _ _ q17 _ _ q35 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 (Type 1) Type) q46 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q28 Type ℕ) q48 :)
      have q65 := @instAddHy._proof_1 ℕ instAddNat (hval (ieval f i)) 1
      have q77 := fun (q66 : ShelfModel.Stage) => have q75 := (fun (q67 : ShelfModel.Sample → ℕ) (q68 : NSA.Rep q66 n q67) => have q69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q67
        (@Transfer.Prog.models_empty q66) q68 :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin
        (q67 i)) (@Transfer.Prog.models_empty q66) q70 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q67 i)) q71 q70 :); have q73 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ q72 :); have q74 := (@Transfer.Prog.fits q66 ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2 → Fin ρ.2) (fun ρ => Fin.rev) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (Arr (HFin n)
        (HFin n)) (fun i => ⟨PUnit.unit, q67 i⟩) q69 q73 :); (Transfer.doneBase q66 _ q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q66 Type ℕ) q75 :)
      have q103 := fun (q1 : ShelfModel.Stage) => have q101 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : NSA.Rep q1 n q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q100 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fin (q2 (q6.run i))) (q8 : NSA.Rep q6.stage i q7) => have q98 := (fun
        (q9 : ShelfModel.Sample → Type) (q10 : NSA.Rep q6.stage A q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ q9 (@Transfer.Prog.models_empty q6.stage) q10 :);
        have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q11 (@Transfer.tr_std q6.stage Type ℕ) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :);
        have q97 := (fun (q14 : Reidx q6.stage) (q15 : (i : ShelfModel.Sample) → q9 (q14.run i) → ℕ) (q16 : NSA.Rep q14.stage x q15) => have q95 := (fun (q18 : Reidx q14.stage) (q19 : (i : ShelfModel.Sample) → q9 (q14.run (q18.run i)))
        (q20 : NSA.Rep q18.stage a q19) => have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q6.run (q14.run (q18.run i)))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q14) q18) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.2) (HFin n) _ i _ (fun i => q7 (q14.run (q18.run i))) q21 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 n i) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i) _ (fun i => (q7 (q14.run (q18.run i))).val) (@Transfer.Prog.models_empty q18.stage) q23 :);
        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q24 (@Transfer.tr_std q18.stage ℕ 1) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval i) 1) _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval i + 1) _ (fun i => (q7 (q14.run (q18.run i))).val + 1) (@Transfer.Prog.models_empty q18.stage) q26 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ A _ (fun i => q9 (q14.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q10 q14) q18) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2
        (q6.run (q14.run (q18.run i)))) q51 (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q14) q18) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℕ) q17 _ x _ (fun i => q15 (q18.run i)) q52 (Rep.reidx q16 q18) :);
        have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q50) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℕ) _ (fun i => ℕ) q51
        (@Transfer.tr_std q18.stage Type ℕ) :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q17 _ y _ (fun i a => q2 (q6.run (q14.run (q18.run i))) - q15 (q18.run i) a) q55 q54 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q19 q56 q20 :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 A (fixed ℕ) y a) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ieval y a) _ (fun i => q2 (q6.run (q14.run (q18.run i))) - q15 (q18.run i) (q19 i)) q27 q58 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q17 _ x _ (fun i => q15 (q18.run i)) q55 (Rep.reidx q16 q18) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) A _ a _ q19 q61 q20 :); have q63 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 A (fixed ℕ) x a) _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ieval x a) _ (fun i => q15 (q18.run i) (q19 i)) (@Transfer.Prog.models_empty q18.stage) q63 :);
        have q78 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q77) _ q21 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q6.run (q14.run (q18.run i)))))
        (@Transfer.Prog.models_empty q18.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q21) :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ (HFin n) _ (fun i => Fin (q2 (q6.run (q14.run (q18.run i))))) q79 q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr (HFin n) (HFin n)) _ f _ (fun i => Fin.rev) q81 q78 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (HFin n) _ i _ (fun i => q7 (q14.run (q18.run i))) q82 (Rep.reidx (Rep.reidx q8 q14) q18) :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (HFin n)
        (HFin n) f i) _ q83 :); have q85 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin n) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty n) (ieval f i) (fun i =>
        ⟨PUnit.unit, q2 (q6.run (q14.run (q18.run i)))⟩) (fun i => Fin.rev (q7 (q14.run (q18.run i)))) q21 q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 n (ieval f i)) _ q85 :);
        have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval f i)) _ (fun i => (Fin.rev (q7 (q14.run (q18.run i)))).val) (@Transfer.Prog.models_empty q18.stage) q86 :); have q88 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q87 (@Transfer.tr_std q18.stage ℕ 1) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval (ieval f i) + 1) _ (fun i => (Fin.rev (q7 (q14.run
        (q18.run i)))).val + 1) q64 (Transfer.Prog.rep_read _ _ _ _ _ q65 _ q88) :); have q90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q89 :); have q93 := (fun (q91 : ShelfModel.Sample) => @q0 (q2 (q6.run (q14.run
        (q18.run q91)))) (q7 (q14.run (q18.run q91))) (q9 (q14.run (q18.run q91))) (q15 (q18.run q91)) (q19 q91) :); have q94 := (Transfer.finish _ _ (Transfer.tr_iff _ _ _ _ q60 q90) q93 :); (Transfer.doneBase q18.stage _ q94 :) :);
        (Transfer.discharge _ _ _ _ _ (Rep.reidx q10 q14) q95 :) :); (Transfer.discharge _ _ q17 _ _ q13 q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage (Type 1) Type) q98 :) :); (Transfer.discharge _ _
        (HFin n) _ _ q5 q100 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q101 :)
      exact Transfer.doneClose _ _ q103); rename_i qc0; clear A s x n qc0 fall h l mn y k f hf i a; intro n i A x a)
  simp only [Fin.val_rev]
  omega

end Screen.Paint
end OAI.NumberTheory.EllipticRank.SAM

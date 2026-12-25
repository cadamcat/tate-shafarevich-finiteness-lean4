-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Game
public import OAI.NumberTheory.EllipticRank.Flux.Yield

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

namespace Mix
variable {t : Template m.C}

/-- Histogram code (not necessarily valid). -/
abbrev File (p : Job m) := p.tests ⟶ᵢ HFin (EjN 19 + 1)
/-- One menu for each file. -/
abbrev Deck (p : Job m) := File p ⟶ᵢ Page ⟶ᵢ p.tests

/-- Approachability property of a deck (`Game.strategy`). -/
def Strategy (d : Deck p) :=
  ∀ (u : File p ⟶ᵢ p.tests ⟶ᵢ ℝˢ) (R : ℝˢ),
    (∀ c j, |u c j| ≤ R) →
    (∀ c, hsum (fun i => u c (d c i)) ≤ -(hcard p.tests * R)) →
    ∃ c : Round ⟶ᵢ File p, ∀ j, (max (hsum (fun i => u (c i) j)) 0)^2 ≤
      (EjN 10 : ℝˢ) * (hcard p.tests * R^2)

set_option maxHeartbeats 4000000 in
theorem strategy (p : Job m) : ∃ d : Deck p, Strategy d := by
  have ne := p.ok.exists_test
  have fi := z.G.small_hFinite p.tests
  have pos : 0 < EjN 19 := by exact_mod_cast (show (0 : ℝˢ) < EjN 19 by (set_option backward.isDefEq.respectTransparency false in
                                                                         have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                                         let q4 := Q 510000000
                                                                         have q5 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                              (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 3 (Tropic.Op.sub q3 (Ej 0) (Ej 19)) 15 rfl rfl
                                                                         have q6 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                              (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 1 (Ej 19) 15 rfl rfl
                                                                         have q7 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                              (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 4 (Ej 0) 15 rfl rfl
                                                                         have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q3 (Ej 0) (Ej 19))
                                                                         have q9 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 5 _ 15 rfl rfl) q4 _ (@Tropic.spot_intro q3 _ 6 q4 15 rfl rfl) _ _ q7
                                                                           (@Tropic.Op.subRow q3 _ q4))
                                                                         have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 0 _ 15 rfl rfl) _ _ q6 _ _ (@Tropic.spot_intro q3 _ 2 _ 15 rfl rfl)
                                                                           (@Tropic.Op.subRow q3 _ _))
                                                                         have q11 := Tropic.Lin.rzPlus _ _ _ q10 _ (Tropic.Lin.rzPlus _ _ _ q8 _ q9)
                                                                         have q14 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                               (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 2 (hnatCast (EjN 19)) 15 rfl rfl
                                                                         have q17 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                               (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 0 (Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) 15 rfl rfl
                                                                         have q18 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19))) (Tropic.Op.eqSub q3 (hnatCast (EjN 19)) (Ej 19)) (EjN_cast 19)
                                                                         have q19 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 (Tropic.Step.of_zero _ _ false q18)
                                                                         have q20 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (Ej 0) (Ej 19))) (Tropic.Op.leSub q3 (Ej 0) (Ej 19)) (@And.left _ _ (@Ej_trigger _))
                                                                         have q21 := @Iff.mp _ (Tropic.Good q3 false false (Tropic.Op.sub q3 (Ej 0) q4)) (Tropic.Op.eqSub q3 (Ej 0) q4) (And.left (And.right (Ej_trigger 0)))
                                                                         have q22 := Tropic.spot_intro q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1
                                                                                                               (fun h => Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19))
                                                                           fun h => Ej 0) (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) 5 (Tropic.Op.sub q3 (Ej 0) q4) 15 rfl rfl
                                                                         have q23 := Tropic.Lin.ofGood _ _ _ q4 _ _ _ q22 (Tropic.Step.of_zero _ _ false q21)
                                                                         have q24 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q5 q20) (Tropic.Pack.spot
                                                                           (Nat.pow 15 5)) q23
                                                                         have q25 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q19 _ q24
                                                                         have q27 := fun (q1 : @Not (@LT.lt (NSA.Obj.El (fixed ℝ)) _ 0 (hnatCast (EjN 19)))) => have q13 := (fun (q12 : ¬Tropic.Good q3 true true (hnatCast (EjN 19))) => q1
                                                                           (@Iff.mpr _ _ (@Tropic.Op.ltNot q3 _ _) q12) :); have q15 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q14 (Classical.byContradiction q13) :);
                                                                           have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q15 :);
                                                                           (Tropic.Lin.finish q3 ({ base := 15, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (hnatCast (EjN 19)) (Ej 19)) (Tropic.fork q3 1 (fun h =>
                                                                                                      Ej 19) fun h => hnatCast (EjN 19))) (Tropic.fork q3 4 (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (Ej 0) (Ej 19)) fun h => Ej 0)
                                                                              (Tropic.fork q3 5 (fun h => Tropic.Op.sub q3 (Ej 0) q4) fun h => q4)) }) true q4 true (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.spot_intro _ _ 6 _ 15 rfl rfl)
                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
                                                                              (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                                              (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                              (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 5)))))
                                                                              (Tropic.Lin.plus _ _ _ _ _ q16 _ q25) 0 (@Tropic.checked q3 _ _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q4) (@And.left _ _ (@Q_large _))) :)
                                                                         exact Classical.byContradiction q27))
  unfold Strategy
  unfold Deck File Page Round
  generalize p.toRequest.tests = X at *
  (suffices q0 : ∀ (x11 : Type), (Nonempty x11) → (Finite x11) → ∀ (capture : ℕ), (@LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture) → ∀ (x16 : Finite (Fin capture)), ∀ (x17 : ℕ), ∀ (x18 : Finite (Fin x17)), @Exists
     ((x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → Fin capture → x11) (fun (d : (x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → Fin capture → x11) =>
     ∀ (u : (x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) → x11 → ℝ), ∀ (R : ℝ), (∀ (c : x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), ∀ (j : x11), @LE.le ℝ _
     (@abs ℝ instDistribLatticeOfLinearOrder.toLattice _ (u c j)) R) → (∀ (c : x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))), @LE.le ℝ _ (@FMeasure.eval (Fin capture) (@FMeasure.count (Fin capture)
     (@Finset.univ (Fin capture) (@Fintype.ofFinite (Fin capture) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin capture⟩, x16⟩)))) (fun i => u c (d c i))) (-(Nat.cast (Nat.card x11) * R))) → @Exists ((Fin x17) → x11 → @Fin
     (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (fun (c : (Fin x17) → x11 → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) => ∀ (j : x11), @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _
     (@FMeasure.eval (Fin x17) (@FMeasure.count (Fin x17) (@Finset.univ (Fin x17) (@Fintype.ofFinite (Fin x17) (HFinset.univ._proof_1 ⟨⟨PUnit.unit, Fin x17⟩, x18⟩)))) (fun i => u (c i) j)) 0) 2) (Nat.cast x17 * (Nat.cast
     (Nat.card x11) * R ^ 2)))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q12 := EjN 19
      let q18 := HFin q12
      let q25 := EjN 10
      let q26 := HFin q25
      let q39 := q12 + 1
      let q42 := HFin q39
      let q45 := Arr X q42
      let q50 := Arr q18 X
      let q54 := Arr q45 q50
      let q65 := fixed ℝ
      let q66 := Arr X q65
      let q70 := Arr q45 q66
      have q136 := instHFiniteHFin q12
      let q137 := HFinset.univ q18
      let q138 := HMeasure.count q137
      let q139 := HFinset.pred (HMeasure.supp q138)
      let q188 : (Hy ℝ) := hnatCast (hcard X)
      have q200 := instHFiniteHFin q12
      let q210 := Arr q26 q45
      have q219 := instHFiniteHFin q25
      let q223 := HFinset.univ q26
      let q224 := HMeasure.count q223
      let q225 := HFinset.pred (HMeasure.supp q224)
      let q277 : (Hy ℝ) := hnatCast q25
      have q297 := instHFiniteHFin q25
      have q322 := fun (q1 : ShelfModel.Stage) => have q320 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 X q2) => have q318 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Nonempty (q2 (q5.run i))) =>
        have q7 := (Transfer.tr_fact (IsHFinite X) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ X _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 q4 _ X q2 q3 q5))) :); have q317 := (fun
        (q8 : Reidx q5.stage) (q9 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run (q8.run i)))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.tr_std q8.stage ℕ 0) :); have q315 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q8.stage q12 q10) => have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ q10 q13 q11 :);
        have q15 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q14 :); have q314 := (fun (q16 : Reidx q8.stage) (q17 : ∀ (i : ShelfModel.Sample), 0 < q10 (q16.run i)) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q18 _ (fun i => Fin (q10 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q16.stage)
        (@Rep.reidx _ _ _ q12 q10 q11 q16))) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q19 :); have q312 := (fun (q21 : Reidx q16.stage) (q22 : ∀ (i : ShelfModel.Sample), Finite (Fin (q10 (q16.run
        (q21.run i))))) => have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q8) q16) q21 :); have q310 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q21.stage q25 q23) => have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ q25 _ q23 (@Transfer.Prog.models_empty q21.stage) q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin
        (q23 i)) (@Transfer.Prog.models_empty q21.stage) q28 :); have q30 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q29 :); have q308 := (fun (q31 : Reidx q21.stage) (q32 : ∀ (i : ShelfModel.Sample), Finite (Fin (q23
        (q31.run i)))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run i)))))) (@Transfer.Prog.models_empty q31.stage) (Rep.reidx q33 q31) :);
        have q35 := (Rep.reidx (Rep.reidx (Rep.reidx q11 q16) q21) q31 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q10 (q16.run (q21.run (q31.run i))))
        (@Transfer.Prog.models_empty q31.stage) q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q36 (@Transfer.tr_std q31.stage ℕ 1) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat q12 1) _ q37 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => q10 (q16.run (q21.run (q31.run i))) + 1) (@Transfer.Prog.models_empty q31.stage) q38 :);
        have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run i))) + 1)) q34 q41 :);
        have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → Fin (q10 (q16.run
        (q21.run (q31.run i))) + 1)) (@Transfer.Prog.models_empty q31.stage) q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run i)))))
        (@Transfer.Prog.models_empty q31.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q36) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run i)))))) q47
        (Rep.reidx q33 q31) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q48 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run i)))) → q2
        (q5.run (q8.run (q16.run (q21.run (q31.run i)))))) q46 q49 :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q51 :); have q302 := (fun (q53 : NSA.Obj.El q54) (q55 : Reidx q31.stage)
        (q56 : (i : ShelfModel.Sample) → (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i))))) → q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run i))))))) (q57 : Rep q55.stage q53 q56) => have q58 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ _ _ q12 _ q35 q55)) (@Transfer.tr_std _ ℕ _)) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _
        (fun i => q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1) (@Transfer.Prog.models_empty q55.stage) q58 :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ X _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i))))))) (@Transfer.Prog.models_empty q55.stage) (@Rep.reidx _ q4 _ X _ (Rep.reidx q33 q31) q55) :); have q62 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q42 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) q61 q60 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) (@Transfer.Prog.models_empty q55.stage) q63 :);
        have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q66 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → ℝ) q64 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q61 (@Transfer.tr_std _ Type ℝ))) :); have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q300 := (fun (q69 : NSA.Obj.El q70) (q71 : Reidx q55.stage)
        (q72 : (i : ShelfModel.Sample) → (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))) + 1)) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run
        (q71.run i))))))) → ℝ) (q73 : Rep q71.stage q69 q72) => have q203 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q31) q55) q71 :);
        have q298 : (∀ (q74 : NSA.Obj.El q65), ∀ (q75 : Reidx q71.stage), ∀ (q76 : ShelfModel.Sample → ℝ), (Rep q75.stage q74 q76) → @Transfer.Tr q75.stage ((∀ (x : NSA.Obj.El q45) (j : NSA.Obj.El X), |ieval
          (ieval q69 x) j| ≤ q74) → (∀ (x : NSA.Obj.El q45), (hsum fun (i : NSA.Obj.El q18) => ieval (ieval q69 x) (ieval (ieval q53 x) i)) ≤ -(q188 * q74)) → ∃ (x : NSA.Obj.El q210), ∀ (j : NSA.Obj.El X), max (hsum fun
          (i : NSA.Obj.El q26) => ieval (ieval q69 (ieval x i)) j) (OfNat.ofNat (nat_lit 0)) ^ OfNat.ofNat (nat_lit 2) ≤ q277 * (q188 * q74 ^ OfNat.ofNat (nat_lit 2))) (fun (i : ShelfModel.Sample) => (∀ (y : q2 (q5.run (q8.run (q16.run
          (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))), |q72
          (q75.run i) y j| ≤ q76 i) → (∀ (y : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)), @LE.le ℝ _ (@FMeasure.eval (Fin
          (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run
          (q75.run i)))))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))))) (fun i_1 => q72 (q75.run i) y (q56 (q71.run (q75.run i)) y i_1))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run
          (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))))) * q76 i))) → @Exists (Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10
          (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) (fun (y : Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10
          (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))), @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23
          (q31.run (q55.run (q71.run (q75.run i)))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run i)))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run i)))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run
          (q71.run (q75.run i))))))))) (fun i_1 => q72 (q75.run i) (y i_1) j)) 0) 2) (Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run i))))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run
          (q75.run i)))))))))) * q76 i ^ 2)))) :) := (fun (q74 : NSA.Obj.El q65) (q75 : Reidx q71.stage) (q76 : ShelfModel.Sample → ℝ) (q77 : Rep q75.stage q74 q76) => have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _
        (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _
        (Rep.reidx q33 q31) q55) q71) q75) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))) (@Transfer.Prog.models_empty q75.stage)
        (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _ q35 q55) q71) q75) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q79 (@Transfer.tr_std q75.stage ℕ 1) :);
        have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 1) _ q80 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => q10 (q16.run (q21.run (q31.run (q55.run (q71.run
        (q75.run i)))))) + 1) (@Transfer.Prog.models_empty q75.stage) q81 :); have q83 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Fin (q10
        (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) q78 q83 :); have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q130 := (fun (q86 : NSA.Obj.El q45) (q87 : Reidx q75.stage)
        (q88 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run i))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run i))))))) + 1))
        (q89 : Rep q87.stage q86 q88) => have q90 := (Rep.reidx (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (Rep.reidx q33 q31) q55) q71) q75) q87 :); have q105 := (Rep.reidx (@Rep.reidx _ _ _ q12 _
        (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _ q35 q55) q71) q75) q87 :); have q128 : (∀ (q91 : NSA.Obj.El X) (q92 : Reidx q87.stage) (q93 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run
                                                                                     (q75.run (q87.run (q92.run i))))))))))), Rep q92.stage (α := fun (i : ShelfModel.Sample) => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run
                                                                                     (q75.run (q87.run (q92.run i))))))))))) q91 q93 → Transfer.Tr q92.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun
                                                                                     (ρ : (_ : (_ : Unit) × ℝ) × ℝ) => ρ.fst (β := fun (ρ : (_ : Unit) × ℝ) => ℝ).snd (β := fun (ρ : Unit) => ℝ) ≤ ρ.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ))
                                                                                     (Transfer.Prog.push ((_ : Unit) × ℝ) (fun (ρ : (_ : Unit) × ℝ) => ℝ) q65 (Transfer.Prog.push Unit (fun (ρ : Unit) => ℝ) q65 Transfer.Prog.empty |ieval
                                                                                     (ieval q69 q86) q91|) q74)) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (ρ : Unit) => ℝ) (Sigma.fst (β := fun
                                                                                     (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q72 (q75.run (q87.run (q92.run i))) (q88
                                                                                     (q92.run i)) (q93 i)|) (q76 (q87.run (q92.run i))))) : ℝ) (Sigma.snd (β := fun (ρ : (_ : Unit) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : Unit) × ℝ) => ℝ)
                                                                                     (Sigma.mk (β := fun (ρ : Unit) => ℝ) () |q72 (q75.run (q87.run (q92.run i))) (q88 (q92.run i)) (q93 i)|) (q76 (q87.run (q92.run i)))) : ℝ)) := (fun
        (q91 : NSA.Obj.El X) (q92 : Reidx q87.stage) (q93 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i))))))))))) (q94 : Rep q92.stage q91 q93) => let q95 := (ieval
        (ieval q69 q86) q91 :); have q96 := (@internal_abs ℝ Real.linearOrder Real.instAddGroup q95 :); have q104 := (fun (q97 : ShelfModel.Stage) => have q102 := (fun (q98 : ShelfModel.Sample → ℝ) (q99 : Rep q97 q95 q98) =>
        have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q95 _ q98 (@Transfer.Prog.models_empty q97) q99 :); have q101 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => |ρ.2|) _ q65 _ q100 (@Transfer.tr_std q97 Type ℝ) :);
        (Transfer.doneBase q97 _ q101 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q97 Type ℝ) q102 :) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q10 (q16.run (q21.run (q31.run
        (q55.run (q71.run (q75.run (q87.run (q92.run i))))))))) (@Transfer.Prog.models_empty q92.stage) (Rep.reidx q105 q92) :); have q107 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q106
        (@Transfer.tr_std q92.stage ℕ 1) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 1) _ q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _ (fun i => q10 (q16.run
        (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i)))))))) + 1) (@Transfer.Prog.models_empty q92.stage) q108 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i))))))))))) (@Transfer.Prog.models_empty q92.stage)
        (@Rep.reidx _ q4 _ X _ q90 q92) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i)))))))) + 1)) q111 q110 :);
        have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q87.run (q92.run i)))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i)))))))) + 1)) (@Transfer.Prog.models_empty q92.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q66 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i)))))))))) → ℝ) q114 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q65 _ _ q111
        (@Transfer.tr_std _ Type ℝ))) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q70 _ q69 _ (fun i => q72 (q75.run (q87.run (q92.run i)))) q115 (@Rep.reidx _ q70 _ q69 _ (@Rep.reidx _ q70 _ q69 _
        (@Rep.reidx _ q70 _ q69 q72 q73 q75) q87) q92) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q45 _ q86 _ (fun i => q88 (q92.run i)) q116 (@Rep.reidx _ q45 _ q86 q88 q89 q92) :);
        have q118 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q45 q66 q69 q86) _ q117 :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => ℝ) q111 (@Transfer.tr_std q92.stage Type ℝ) :);
        have q120 := (@Transfer.Prog.models_push q92.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty X) q65) (ieval q69 q86) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run (q92.run i))))))))))⟩, ℝ⟩) (fun i => q72 (q75.run (q87.run (q92.run i)))
        (q88 (q92.run i))) q119 q118 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ q91 _ q93 q120 q94 :); have q122 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 X q65 (ieval q69 q86) q91) _ q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q95 _ (fun i => q72 (q75.run (q87.run (q92.run i))) (q88 (q92.run i)) (q93 i)) (@Transfer.Prog.models_empty q92.stage) q122 :);
        have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q104) _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ (|q95|) _ (fun i => |q72 (q75.run (q87.run (q92.run i))) (q88 (q92.run i))
        (q93 i)|) (@Transfer.Prog.models_empty q92.stage) (Transfer.rep_rewrite _ _ _ q96 _ _ q124) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q74 _ (fun i => q76 (q87.run (q92.run i))) q125 (Rep.reidx
        (Rep.reidx q77 q87) q92) :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q126 :) :); (@Transfer.tr_all q87.stage X (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q87.run i))))))))))
        (fun j => |ieval (ieval q69 q86) j| ≤ q74) (fun i j => |q72 (q75.run (q87.run i)) (q88 i) j| ≤ q76 (q87.run i)) q90 q128 :) :); have q131 := (Transfer.tr_all q45 _ (fun c => ∀ (j : NSA.Obj.El X), |ieval (ieval q69 c) j| ≤ q74)
        (fun i c => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))), |q72 (q75.run i) c j| ≤ q76 i) q85 q130 :); let q189 := (q188 * q74 :);
        have q201 : (∀ (q132 : NSA.Obj.El q45), ∀ (q133 : Reidx q75.stage), ∀ (q134 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) → Fin (q10 (q16.run (q21.run
          (q31.run (q55.run (q71.run (q75.run (q133.run i))))))) + 1)), (Rep q133.stage q132 q134) → @Transfer.Tr q133.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push
          ((_ : Unit) × ℝ) (fun ρ => ℝ) q65 (Transfer.Prog.push Unit (fun ρ => ℝ) q65 Transfer.Prog.empty (hsum fun i => ieval (ieval q69 q132) (ieval (ieval q53 q132) i))) (-q189))) (fun (i : ShelfModel.Sample) => @LE.le ℝ _
          (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ => ℝ) () (@FMeasure.eval (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
          (q133.run i))))))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))
          (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))))) (fun i_1 => q72 (q75.run (q133.run i)) (q134 i) (q56 (q71.run (q75.run (q133.run i))) (q134 i) i_1)))) (-(Nat.cast (Nat.card
          (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))))) * q76 (q133.run i)))))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ =>
          ℝ) () (@FMeasure.eval (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@Finset.univ (Fin
          (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))))) (fun i_1 => q72 (q75.run (q133.run i))
          (q134 i) (q56 (q71.run (q75.run (q133.run i))) (q134 i) i_1)))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))))) * q76 (q133.run i))))))) := (fun
        (q132 : NSA.Obj.El q45) (q133 : Reidx q75.stage) (q134 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run
        (q75.run (q133.run i))))))) + 1)) (q135 : Rep q133.stage q132 q134) => let q140 := (opackOn q139 fun i => ieval (ieval q69 q132) (ieval (ieval q53 q132) i) :); have q141 := (Rep.reidx (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _
        (@Rep.reidx _ _ _ q12 _ q35 q55) q71) q75) q133 :); have q142 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))
        (@Transfer.Prog.models_empty q133.stage) q141 :); have q143 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q142 :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Fin (q10 (q16.run (q21.run
        (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@Transfer.Prog.models_empty q133.stage) q143 :); have q147 := (fun (q145 : ShelfModel.Sample) => q22 (q31.run (q55.run (q71.run (q75.run (q133.run q145))))) :);
        have q148 := (@Transfer.Prog.models_assumeProof q133.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q136 (fun i => ⟨PUnit.unit, Fin (q10 (q16.run
        (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))⟩) q147 q144 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q136) _ q148 :); have q150 := (@Transfer.Prog.models_push q133.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q18) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q137 (fun i => ⟨PUnit.unit, Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q133.run i))))))))⟩) (fun (i : ShelfModel.Sample) => @Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run
        (q75.run (q133.run i))))))))))) q144 q149 :); have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q18 q137) _ q150 :); have q152 := (@Transfer.Prog.models_push q133.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
        FMeasure ρ.2) (HMeasure q18) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) q138 (fun i => ⟨PUnit.unit, Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))⟩) (fun
        (i : ShelfModel.Sample) => @FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))
        (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))))) q144 q151 :); have q158 := (Rep.reidx (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _
        (Rep.reidx q33 q31) q55) q71) q75) q133 :); have q183 := (fun (q153 : NSA.Obj.El q18) (q154 : Reidx q133.stage) (q155 : (i : ShelfModel.Sample) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run
        (q154.run i)))))))))) (q156 : Rep q154.stage q153 q155) => have q157 := (@ieval._proof_1 X q65 (ieval q69 q132) (ieval (ieval q53 q132) q153) :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2
        (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i))))))))))) (@Transfer.Prog.models_empty q154.stage) (Rep.reidx q158 q154) :); have q160 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q4 _ q65 _ (fun i => ℝ) q159 (@Transfer.tr_std q154.stage Type ℝ) :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ _ (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ _ _ q12 _ q141 q154)) (@Transfer.tr_std _ ℕ _)) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q39 _ (fun i => q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))) + 1) (@Transfer.Prog.models_empty q154.stage) q161 :); have q163 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))) + 1)) q159 q163 :);
        have q165 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q164 :); have q166 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q133.run (q154.run i)))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))) + 1)) (@Transfer.Prog.models_empty q154.stage) q165 :); have q167 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q66 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))))) → ℝ) q166 (@Transfer.Prog.rep_readType _ _ _ _ _ q160) :);
        have q168 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q70 _ q69 _ (fun i => q72 (q75.run (q133.run (q154.run i)))) q167 (@Rep.reidx _ q70 _ q69 _ (@Rep.reidx _ q70 _ q69 _
        (@Rep.reidx _ q70 _ q69 q72 q73 q75) q133) q154) :); have q169 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q45 _ q132 _ (fun i => q134 (q154.run i)) q168 (@Rep.reidx _ q45 _ q132 q134 q135 q154) :);
        have q170 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q45 q66 q69 q132) _ q169 :); have q171 := (@Transfer.Prog.models_push q154.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty X) q65) (ieval q69 q132) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run
        (q75.run (q133.run (q154.run i))))))))))⟩, ℝ⟩) (fun i => q72 (q75.run (q133.run (q154.run i))) (q134 (q154.run i))) q160 q170 :); have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q18 _ (fun i => Fin (q10 (q16.run
        (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))))) (@Transfer.Prog.models_empty q154.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q12 _ _
        (@Transfer.Prog.models_empty q154.stage) (@Rep.reidx _ _ _ q12 _ q141 q154))) :); have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q133.run (q154.run i))))))))))) q172 (Rep.reidx q158 q154) :); have q174 := (Rep.reidx (@Rep.reidx _ q54 _ q53 _ (@Rep.reidx _ q54 _ q53 _ (@Rep.reidx _ q54 _ q53 q56 q57 q71) q75) q133) q154 :);
        have q175 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i))))))))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run
        (q71.run (q75.run (q133.run (q154.run i))))))))))) q166 (@Transfer.Prog.rep_readType _ _ _ _ _ q173) :); have q176 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q54 _ q53 _ (fun i => q56 (q71.run (q75.run (q133.run
        (q154.run i))))) q175 q174 :); have q177 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q45 _ q132 _ (fun i => q134 (q154.run i)) q176 (@Rep.reidx _ q45 _ q132 q134 q135 q154) :); have q178 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q45 q50 q53 q132) _ q177 :); have q179 := (@Transfer.Prog.models_push q154.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q50 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q18) X) (ieval q53 q132) (fun i => ⟨⟨PUnit.unit, Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i)))))))))⟩, q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run (q154.run i))))))))))⟩) (fun i => q56 (q71.run (q75.run (q133.run (q154.run i)))) (q134 (q154.run i))) q173 q178 :); have q180 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q18 _ q153 _ q155 q179 q156 :); have q181 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q18 X (ieval q53 q132) q153) _ q180 :); have q182 := (@Transfer.Prog.models_push q154.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) X (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty X) q65) (ieval q69 q132)) (ieval (ieval q53 q132) q153) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run
        (q154.run i))))))))))⟩, ℝ⟩, q72 (q75.run (q133.run (q154.run i))) (q134 (q154.run i))⟩) (fun i => q56 (q71.run (q75.run (q133.run (q154.run i)))) (q134 (q154.run i)) (q155 i)) q171 q181 :);
        (Transfer.Prog.rep_read _ _ _ _ _ q157 _ q182 :) :); have q184 := (opackOn_rep q18 _ (fun i => ieval (ieval q69 q132) (ieval (ieval q53 q132) i)) _ _ (fun i i_1 => q72 (q75.run (q133.run i)) (q134 i) (q56 (q71.run (q75.run
        (q133.run i))) (q134 i) i_1)) q143 (@Transfer.tr_std q133.stage Type ℝ) q183 q139 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q18 q65) _ q140 _ (fun i i_1 => q72 (q75.run (q133.run i)) (q134 i) (q56
        (q71.run (q75.run (q133.run i))) (q134 i) i_1)) q152 q184 :); have q186 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q18 q138 q140) _ q185 :); have q187 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ (hsum
        fun i => ieval (ieval q69 q132) (ieval (ieval q53 q132) i)) _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@FMeasure.count (Fin (q10 (q16.run
        (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run
        (q71.run (q75.run (q133.run i)))))))))))) (fun i_1 => q72 (q75.run (q133.run i)) (q134 i) (q56 (q71.run (q75.run (q133.run i))) (q134 i) i_1))) (@Transfer.Prog.models_empty q133.stage) q186 :);
        have q190 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 X) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ X _ _ (@Transfer.Prog.models_empty q133.stage) q158) :); have q191 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (hcard X) _ (fun i => Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))))) (@Transfer.Prog.models_empty q133.stage) q190 :);
        have q192 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard X)) _ q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q188 _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i)))))))))))) (@Transfer.Prog.models_empty q133.stage) q192 :); have q194 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q74 _ (fun i => q76 (q133.run i)) q193
        (Rep.reidx q77 q133) :); have q195 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q188 q74) _ q194 :); have q196 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q189 _ (fun i => Nat.cast (Nat.card (q2
        (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q133.run i))))))))))) * q76 (q133.run i)) (@Transfer.Prog.models_empty q133.stage) q195 :); have q197 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instNegHy._proof_1 ℝ Real.instNeg q189) _ q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ (-q189) _ (fun i => -(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q133.run i))))))))))) * q76 (q133.run i))) q187 q197 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q198 :) :); have q202 := (@Transfer.tr_all q75.stage q45 (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run
        (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) (fun c => (hsum fun i => ieval (ieval q69 c) (ieval (ieval q53 c) i)) ≤ -q189) (fun (i : ShelfModel.Sample) => fun
        (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) => @LE.le ℝ _ (@FMeasure.eval (Fin (q10 (q16.run (q21.run
        (q31.run (q55.run (q71.run (q75.run i)))))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))
        (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))))) (fun i_1 => q72 (q75.run i) c (q56 (q71.run (q75.run i)) c i_1))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run
        (q55.run (q71.run (q75.run i)))))))))) * q76 i))) q85 q201 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q23 (q31.run (q55.run (q71.run (q75.run i))))) (@Transfer.Prog.models_empty q75.stage)
        (Rep.reidx q203 q75) :); have q205 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q204 :); have q206 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))))
        (@Transfer.Prog.models_empty q75.stage) q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run
        (q21.run (q31.run (q55.run (q71.run (q75.run i)))))) + 1)) q206 q85 :); have q208 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q207 :); let q278 := (q188 * q74 ^ 2 :);
        have q281 := (@instMulHy._proof_1 ℝ Real.instMul q188 (q74 ^ 2 :) :); have q285 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q74 :); have q294 := (fun (q209 : NSA.Obj.El q210) (q211 : Reidx q75.stage)
        (q212 : (i : ShelfModel.Sample) → Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run i)))))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run i))))))))) → Fin (q10 (q16.run (q21.run (q31.run
        (q55.run (q71.run (q75.run (q211.run i))))))) + 1)) (q213 : Rep q211.stage q209 q212) => have q214 := (Rep.reidx (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ (Rep.reidx q33 q31) q55) q71) q75) q211 :);
        have q245 := (Rep.reidx (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _ (@Rep.reidx _ _ _ q12 _ q35 q55) q71) q75) q211 :);
        have q292 : (∀ (q215 : NSA.Obj.El X), ∀ (q216 : Reidx q211.stage), ∀ (q217 : (i : ShelfModel.Sample) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run
          (q216.run i))))))))))), (Rep q216.stage q215 q217) → @Transfer.Tr q216.stage (Transfer.Prog.readProp ((_ : (_ : Unit) × ℝ) × ℝ) (fun ρ => ρ.fst.snd ≤ ρ.snd) (Transfer.Prog.push ((_ : Unit) × ℝ) (fun ρ => ℝ) q65
          (Transfer.Prog.push Unit (fun ρ => ℝ) q65 Transfer.Prog.empty (max (hsum fun i => ieval (ieval q69 (ieval q209 i)) q215) 0 ^ 2)) (q277 * q278))) (fun (i : ShelfModel.Sample) => @LE.le ℝ _ (@Sigma.snd Unit (fun ρ => ℝ) (@Sigma.fst
          ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ => ℝ) () (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))
          (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run
          (q71.run (q75.run (q211.run (q216.run i))))))))))) (fun i_1 => q72 (q75.run (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i))) 0) 2)) (Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run (q211.run
          (q216.run i))))))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))))) * q76 (q211.run (q216.run i)) ^ 2))))) (@Sigma.snd ((_ : Unit) × ℝ) (fun ρ => ℝ)
          (@Sigma.mk ((_ : Unit) × ℝ) (fun ρ => ℝ) (@Sigma.mk Unit (fun ρ => ℝ) () (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@FMeasure.count (Fin (q23 (q31.run
          (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run
          (q216.run i))))))))))) (fun i_1 => q72 (q75.run (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i))) 0) 2)) (Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))) * (Nat.cast (Nat.card (q2 (q5.run
          (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))))) * q76 (q211.run (q216.run i)) ^ 2))))) :) := (fun (q215 : NSA.Obj.El X) (q216 : Reidx q211.stage) (q217 : (i : ShelfModel.Sample) → q2
        (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))))) (q218 : Rep q216.stage q215 q217) => let q220 := (hsum fun i => ieval (ieval q69 (ieval q209 i)) q215 :);
        let q221 := (max q220 0 :); have q222 := (@instNPowHy._proof_1 ℝ Real.instMonoid.toNPow 2 q221 :); let q226 := (opackOn q225 fun i => ieval (ieval q69 (ieval q209 i)) q215 :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q25 _ (fun i => q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))) (@Transfer.Prog.models_empty q216.stage) (@Rep.reidx _ _ _ q25 _ (@Rep.reidx _ _ _ q25 _ (Rep.reidx q203 q75) q211) q216) :);
        have q228 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q227 :); have q229 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))
        (@Transfer.Prog.models_empty q216.stage) q228 :); have q232 := (fun (q230 : ShelfModel.Sample) => q32 (q55.run (q71.run (q75.run (q211.run (q216.run q230))))) :); have q233 := (@Transfer.Prog.models_assumeProof q216.stage
        ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q26) q219 (fun i => ⟨PUnit.unit, Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run
        (q216.run i)))))))⟩) q232 q229 :); have q234 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.univ._proof_2 _ q219) _ q233 :); have q235 := (@Transfer.Prog.models_push q216.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2)
        (HFinset q26) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q26) q223 (fun i => ⟨PUnit.unit, Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))⟩) (fun (i : ShelfModel.Sample) =>
        @Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))) q229 q234 :);
        have q236 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.count._proof_1 q26 q223) _ q235 :); have q237 := (@Transfer.Prog.models_push q216.stage ((_ : PUnit.{1}) × Type) (fun ρ => FMeasure ρ.2) (HMeasure q26)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q26) q224 (fun i => ⟨PUnit.unit, Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @FMeasure.count (Fin
        (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run
        (q211.run (q216.run i))))))))))) q229 q236 :); have q268 := (fun (q238 : NSA.Obj.El q26) (q239 : Reidx q216.stage) (q240 : (i : ShelfModel.Sample) → Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run
        (q239.run i))))))))) (q241 : Rep q239.stage q238 q240) => have q242 := (@ieval._proof_1 X q65 (ieval q69 (ieval q209 q238)) q215 :); have q243 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ X _ (fun i => q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i)))))))))))) (@Transfer.Prog.models_empty q239.stage) (@Rep.reidx _ q4 _ X _ (@Rep.reidx _ q4 _ X _ q214 q216) q239) :);
        have q244 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q65 _ (fun i => ℝ) q243 (@Transfer.tr_std q239.stage Type ℝ) :); have q246 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q12 _ (fun i => q10 (q16.run (q21.run
        (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i)))))))))) (@Transfer.Prog.models_empty q239.stage) (Rep.reidx (Rep.reidx q245 q216) q239) :); have q247 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _
        (fun i => 1) q246 (@Transfer.tr_std q239.stage ℕ 1) :); have q248 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q12 1) _ q247 :); have q249 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q39 _
        (fun i => q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))) + 1) (@Transfer.Prog.models_empty q239.stage) q248 :); have q250 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q249 :); have q251 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))) + 1)) q243 q250 :);
        have q252 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q251 :); have q253 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run
        (q211.run (q216.run (q239.run i))))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))) + 1)) (@Transfer.Prog.models_empty q239.stage) q252 :);
        have q254 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q66 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))))) → ℝ) q253
        (@Transfer.Prog.rep_readType _ _ _ _ _ q244) :); have q255 := (Rep.reidx (@Rep.reidx _ q70 _ q69 _ (@Rep.reidx _ q70 _ q69 _ (@Rep.reidx _ q70 _ q69 q72 q73 q75) q211) q216) q239 :); have q256 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) q70 _ q69 _ (fun i => q72 (q75.run (q211.run (q216.run (q239.run i))))) q254 q255 :); have q257 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q25 _ (fun i => q23 (q31.run (q55.run (q71.run (q75.run
        (q211.run (q216.run (q239.run i)))))))) (@Transfer.Prog.models_empty q239.stage) (@Rep.reidx _ _ _ q25 _ (@Rep.reidx _ _ _ q25 _ (@Rep.reidx _ _ _ q25 _ (Rep.reidx q203 q75) q211) q216) q239) :);
        have q258 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q257 :); have q259 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run
        (q239.run i))))))))) (@Transfer.Prog.models_empty q239.stage) q258 :); have q260 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q45 _ (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run
        (q216.run (q239.run i))))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))) + 1)) q259 q252 :); have q261 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q210 _ q209 _ (fun i => q212 (q216.run (q239.run i))) q260 (@Rep.reidx _ q210 _ q209 _ (@Rep.reidx _ q210 _ q209 q212 q213 q216) q239) :); have q262 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) q26 _ q238 _ q240 q261 q241 :); have q263 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q26 q45 q209 q238) _ q262 :); have q264 := (@Transfer.Prog.models_push q239.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) q45 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q70 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q45) q66) q69) (ieval q209 q238) (fun i => ⟨⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run
        (q239.run i))))))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run (q239.run i))))))))) + 1)⟩, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run
        (q239.run i))))))))))) → ℝ⟩, q72 (q75.run (q211.run (q216.run (q239.run i))))⟩) (fun i => q212 (q216.run (q239.run i)) (q240 i)) q256 q263 :); have q265 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q45 q66 q69
        (ieval q209 q238)) _ q264 :); have q266 := (@Transfer.Prog.models_push q239.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q66 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty X) q65) (ieval q69 (ieval q209 q238)) (fun i => ⟨⟨PUnit.unit, q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run
        (q239.run i)))))))))))⟩, ℝ⟩) (fun i => q72 (q75.run (q211.run (q216.run (q239.run i)))) (q212 (q216.run (q239.run i)) (q240 i))) q244 q265 :); have q267 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) X _ q215 _ (fun i => q217
        (q239.run i)) q266 (@Rep.reidx _ X _ q215 q217 q218 q239) :); (Transfer.Prog.rep_read _ _ _ _ _ q242 _ q267 :) :); have q269 := (opackOn_rep q26 _ (fun i => ieval (ieval q69 (ieval q209 i)) q215) _ _ (fun i i_1 => q72 (q75.run
        (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i)) q228 (@Transfer.tr_std q216.stage Type ℝ) q268 q225 :); have q270 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ) (Arr q26 q65) _ q226 _ (fun i i_1 => q72 (q75.run
        (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i)) q237 q269 :); have q271 := (Transfer.Prog.rep_read _ _ _ _ _ (@HMeasure.eval._proof_1 q26 q224 q226) _ q270 :); have q272 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) q65 _ q220 _ (fun (i : ShelfModel.Sample) => @FMeasure.eval (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))
        (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))))) (fun i_1 => q72 (q75.run (q211.run
        (q216.run i))) (q212 (q216.run i) i_1) (q217 i))) (@Transfer.Prog.models_empty q216.stage) q271 :); have q273 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ 0 _ (fun i => 0) q272 (@Transfer.tr_std q216.stage ℝ 0) :);
        have q274 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMaxHy._proof_1 ℝ Real.instMax q220 0) _ q273 :); have q275 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q221 _ (fun (i : ShelfModel.Sample) => @max ℝ _ (@FMeasure.eval (Fin
        (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run
        (q211.run (q216.run i)))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))))) (fun i_1 => q72 (q75.run (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i))) 0)
        (@Transfer.Prog.models_empty q216.stage) q274 :); have q276 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ (q221 ^ 2 :) _ (fun (i : ShelfModel.Sample) => @HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run
        (q71.run (q75.run (q211.run (q216.run i)))))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))
        (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))))))) (fun i_1 => q72 (q75.run (q211.run (q216.run i))) (q212 (q216.run i) i_1) (q217 i))) 0) 2) (@Transfer.Prog.models_empty q216.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q222 _ q275) :); have q279 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q25) _ q227 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q277 _ (fun i =>
        Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))) (@Transfer.Prog.models_empty q216.stage) q279 :); have q282 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard X) _ (fun i => Nat.card (q2
        (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))))) (@Transfer.Prog.models_empty q216.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (hcard._proof_1 X) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ X _ _ (@Transfer.Prog.models_empty q216.stage) (@Rep.reidx _ q4 _ X _ q214 q216))) :); have q283 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard X)) _ q282 :);
        have q284 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q188 _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))))))
        (@Transfer.Prog.models_empty q216.stage) q283 :); have q286 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q74 _ (fun i => q76 (q211.run (q216.run i))) (@Transfer.Prog.models_empty q216.stage) (Rep.reidx
        (Rep.reidx q77 q211) q216) :); have q287 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ (q74 ^ 2 :) _ (fun i => q76 (q211.run (q216.run i)) ^ 2 :) q284 (Transfer.Prog.rep_read _ _ _ _ _ q285 _ q286) :);
        have q288 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q65 _ q278 _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i)))))))))))) * q76 (q211.run
        (q216.run i)) ^ 2 :) q280 (Transfer.Prog.rep_read _ _ _ _ _ q281 _ q287) :); have q289 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q277 q278) _ q288 :); have q290 := (Transfer.Prog.models_push _
        (fun ρ => ℝ) q65 _ (q277 * q278) _ (fun i => Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run (q211.run (q216.run i))))))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run
        (q216.run i)))))))))))) * q76 (q211.run (q216.run i)) ^ 2) :) q276 q289 :); (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q290 :) :); (@Transfer.tr_all q211.stage X (fun i => q2 (q5.run (q8.run (q16.run (q21.run (q31.run
        (q55.run (q71.run (q75.run (q211.run i)))))))))) (fun j => max (hsum fun i => ieval (ieval q69 (ieval q209 i)) j) 0 ^ 2 ≤ q277 * q278 :) (fun (i : ShelfModel.Sample) => fun (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run
        (q71.run (q75.run (q211.run i)))))))))) => @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run i))))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run
        (q211.run i))))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run i))))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run (q211.run i)))))))))) (fun i_1 => q72 (q75.run (q211.run i))
        (q212 i i_1) j)) 0) 2) (Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run (q211.run i)))))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run (q211.run i))))))))))) * q76
        (q211.run i) ^ 2)) :) q214 q292 :) :); have q295 := (Transfer.tr_ex q210 _ ((fun c => ∀ (j : NSA.Obj.El X), max (hsum fun i => ieval (ieval q69 (ieval c i)) j) 0 ^ 2 ≤ q277 * q278 : (NSA.Obj.El q210 → Prop)) :) (fun
        (i : ShelfModel.Sample) => fun (c : Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run
        (q75.run i)))))) + 1)) => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i))))))))), @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))))
        (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run (q75.run i)))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run (q75.run i)))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run (q75.run i))))))))) (fun i_1 => q72
        (q75.run i) (c i_1) j)) 0) 2) (Nat.cast (q23 (q31.run (q55.run (q71.run (q75.run i))))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run (q75.run i)))))))))) * q76 i ^ 2)) :) q208 q294 :);
        (Transfer.tr_arrow _ _ _ _ q131 (Transfer.tr_arrow _ _ _ _ q202 q295) :) :); (Transfer.tr_all _ _ (fun (R : NSA.Obj.El q65) => (∀ (c : NSA.Obj.El q45) (j : NSA.Obj.El X), |ieval (ieval q69 c) j| ≤ R) → (∀ (c : NSA.Obj.El q45), (hsum
        fun (i : NSA.Obj.El q18) => ieval (ieval q69 c) (ieval (ieval q53 c) i)) ≤ -(q188 * R)) → ∃ (c : NSA.Obj.El q210), ∀ (j : NSA.Obj.El X), max (hsum fun (i : NSA.Obj.El q26) => ieval (ieval q69 (ieval c i)) j) (OfNat.ofNat
        (nat_lit 0)) ^ OfNat.ofNat (nat_lit 2) ≤ q277 * (q188 * R ^ OfNat.ofNat (nat_lit 2)) :) (fun (i : ShelfModel.Sample) => fun (R : ℝ) => (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i))))))) → Fin (q10
        (q16.run (q21.run (q31.run (q55.run (q71.run i))))) + 1)) (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i)))))))), |q72 i c j| ≤ R) → (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run
        (q71.run i))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))) + 1)), @LE.le ℝ _ (@FMeasure.eval (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run
        (q55.run (q71.run i))))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i)))))))))) (fun i_1 => q72 i c (q56
        (q71.run i) c i_1))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i))))))))) * R))) → @Exists (Fin (q23 (q31.run (q55.run (q71.run i)))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run
        (q55.run (q71.run i))))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))) + 1)) (fun (c : Fin (q23 (q31.run (q55.run (q71.run i)))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i))))))) → Fin
        (q10 (q16.run (q21.run (q31.run (q55.run (q71.run i))))) + 1)) => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i)))))))), @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run
        (q71.run i))))) (@FMeasure.count (Fin (q23 (q31.run (q55.run (q71.run i))))) (@Finset.univ (Fin (q23 (q31.run (q55.run (q71.run i))))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run (q71.run i)))))))) (fun i_1 => q72 i
        (c i_1) j)) 0) 2) (Nat.cast (q23 (q31.run (q55.run (q71.run i)))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run (q71.run i))))))))) * R ^ 2))) :) (@Transfer.tr_std q71.stage Type ℝ) q298 :) :);
        (Transfer.tr_all q70 _ (fun (u : NSA.Obj.El q70) => ∀ (R : NSA.Obj.El q65), (∀ (c : NSA.Obj.El q45) (j : NSA.Obj.El X), |ieval (ieval u c) j| ≤ R) → (∀ (c : NSA.Obj.El q45), (hsum fun (i : NSA.Obj.El q18) => ieval (ieval u c) (ieval
        (ieval q53 c) i)) ≤ -(q188 * R)) → ∃ (c : NSA.Obj.El q210), ∀ (j : NSA.Obj.El X), max (hsum fun (i : NSA.Obj.El q26) => ieval (ieval u (ieval c i)) j) (OfNat.ofNat (nat_lit 0)) ^ OfNat.ofNat
        (nat_lit 2) ≤ q277 * (q188 * R ^ OfNat.ofNat (nat_lit 2)) :) (fun (i : ShelfModel.Sample) => fun (u : (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) → q2
        (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → ℝ) => ∀ (R : ℝ), (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) (j : q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run i))))))), |u c j| ≤ R) → (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)), @LE.le ℝ _ (@FMeasure.eval (Fin (q10
        (q16.run (q21.run (q31.run (q55.run i)))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run
        (q31.run (q55.run i))))))))) (fun i_1 => u c (q56 i c i_1))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))))) * R))) → @Exists (Fin (q23 (q31.run (q55.run i))) → q2 (q5.run (q8.run (q16.run
        (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run (q31.run (q55.run i)))) + 1)) (fun (c : Fin (q23 (q31.run (q55.run i))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i)))))) → Fin (q10 (q16.run (q21.run
        (q31.run (q55.run i)))) + 1)) => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run (q55.run i))))))), @LE.le ℝ _ (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run (q55.run i)))) (@FMeasure.count (Fin (q23 (q31.run
        (q55.run i)))) (@Finset.univ (Fin (q23 (q31.run (q55.run i)))) (Fintype.ofFinite (Fin (q23 (q31.run (q55.run i))))))) (fun i => u (c i) j)) 0) 2) (Nat.cast (q23 (q31.run (q55.run i))) * (Nat.cast (Nat.card (q2 (q5.run (q8.run
        (q16.run (q21.run (q31.run (q55.run i)))))))) * R ^ 2))) :) q68 q300 :) :); have q303 := (Transfer.tr_ex q54 _ (fun (d : NSA.Obj.El q54) => ∀ (u : NSA.Obj.El q70) (R : NSA.Obj.El q65), (∀ (c : NSA.Obj.El q45)
        (j : NSA.Obj.El X), |ieval (ieval u c) j| ≤ R) → (∀ (c : NSA.Obj.El q45), (hsum fun (i : NSA.Obj.El q18) => ieval (ieval u c) (ieval (ieval d c) i)) ≤ -(q188 * R)) → ∃ (c : NSA.Obj.El q210), ∀ (j : NSA.Obj.El X), max (hsum fun
        (i : NSA.Obj.El q26) => ieval (ieval u (ieval c i)) j) (OfNat.ofNat (nat_lit 0)) ^ OfNat.ofNat (nat_lit 2) ≤ q277 * (q188 * R ^ OfNat.ofNat (nat_lit 2)) :) (fun (i : ShelfModel.Sample) => fun (d : (q2 (q5.run (q8.run (q16.run
        (q21.run (q31.run i))))) → Fin (q10 (q16.run (q21.run (q31.run i))) + 1)) → Fin (q10 (q16.run (q21.run (q31.run i)))) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run i)))))) => ∀ (u : (q2 (q5.run (q8.run (q16.run (q21.run
        (q31.run i))))) → Fin (q10 (q16.run (q21.run (q31.run i))) + 1)) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → ℝ), ∀ (R : ℝ), (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → Fin (q10 (q16.run (q21.run
        (q31.run i))) + 1)) (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run i)))))), |u c j| ≤ R) → (∀ (c : q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → Fin (q10 (q16.run (q21.run (q31.run i))) + 1)), @LE.le ℝ _ (@FMeasure.eval
        (Fin (q10 (q16.run (q21.run (q31.run i))))) (@FMeasure.count (Fin (q10 (q16.run (q21.run (q31.run i))))) (@Finset.univ (Fin (q10 (q16.run (q21.run (q31.run i))))) (Fintype.ofFinite (Fin (q10 (q16.run (q21.run (q31.run i))))))))
        (fun i => u c (d c i))) (-(Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))))) * R))) → @Exists (Fin (q23 (q31.run i)) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → Fin (q10 (q16.run (q21.run
        (q31.run i))) + 1)) (fun (c : Fin (q23 (q31.run i)) → q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))) → Fin (q10 (q16.run (q21.run (q31.run i))) + 1)) => ∀ (j : q2 (q5.run (q8.run (q16.run (q21.run (q31.run i)))))), @LE.le ℝ _
        (@HPow.hPow ℝ ℕ ℝ _ (@max ℝ _ (@FMeasure.eval (Fin (q23 (q31.run i))) (@FMeasure.count (Fin (q23 (q31.run i))) (@Finset.univ (Fin (q23 (q31.run i))) (Fintype.ofFinite (Fin (q23 (q31.run i)))))) (fun i => u (c i) j)) 0) 2) (Nat.cast
        (q23 (q31.run i)) * (Nat.cast (Nat.card (q2 (q5.run (q8.run (q16.run (q21.run (q31.run i))))))) * R ^ 2))) :) q52 q302 :); have q306 := (fun (q304 : ShelfModel.Sample) => q0 _ (q6 (q8.run (q16.run (q21.run (q31.run q304))))) (q9
        (q16.run (q21.run (q31.run q304)))) _ (q17 (q21.run (q31.run q304))) (q22 (q31.run q304)) _ (q32 q304) :); (Transfer.doneBase q31.stage _ (Transfer.finish _ _ q303 q306) :) :); (Transfer.dischargeProof _ _ _ (id
        (instHFiniteHFin q25)) _ (Transfer.tr_fact (IsHFinite q26) _ q30) q308 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q21.stage Type ℕ) q310 :) :); (Transfer.dischargeProof _ _ _ (id (instHFiniteHFin q12)) _
        (Transfer.tr_fact (IsHFinite q18) _ q20) q312 :) :); (Transfer.dischargeProof _ _ _ pos _ q15 q314 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage Type ℕ) q315 :) :);
        (Transfer.dischargeProof _ _ _ fi _ q7 q317 :) :); (Transfer.dischargeProof _ _ _ ne _ (Transfer.tr_nonempty _ _ q3) q318 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q320 :)
      exact Transfer.doneClose _ _ q322); clear pos X ne fi; intro X ne fi capture pos capture capture capture)
  obtain ⟨d,e⟩ := Game.strategy (X := X) pos
  simp only [FMeasure.eval_count, ← finsum_eq_sum_of_fintype]
  exact ⟨d,fun u R => e u R _⟩

instance (p : Job m) : HFinite (File p) := by
  have fi := z.G.small_hFinite p.tests
  unfold File
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x14 : ℕ), @Finite (capture → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x14 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 _ _ _
      let q11 := EjN 19 + 1
      let q16 := Arr p.tests (HFin q11)
      have q27 := fun (q1 : ShelfModel.Stage) => have q25 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 p.tests q2) => have q4 := (Transfer.tr_fact (IsHFinite p.tests) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q24 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _
        (fun ρ => Type) (GermKit.U.standard Type) _ p.tests _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q22 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage (EjN 19) q7) =>
        have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (EjN 19) 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ q7
        (@Transfer.Prog.models_empty q5.stage) q8) (@Transfer.tr_std _ ℕ _)) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q11 _ (fun i => q7 i + 1) (@Transfer.Prog.models_empty q5.stage) q10 :);
        have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin q11) _ (fun i => Fin (q7 i + 1)) q9 q13 :);
        have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q16 _ (fun i => q2 (q5.run i) → Fin (q7 i + 1))
        (@Transfer.Prog.models_empty q5.stage) q15 :); have q18 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q17 :); have q20 := (fun (q19 : ShelfModel.Sample) => q0 _ (q6 q19) (q7 q19) :); have q21 := (Transfer.finish _ _
        (Transfer.tr_fact (IsHFinite q16) _ q18) q20 :); (Transfer.doneBase q5.stage _ q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q5.stage Type ℕ) q22 :) :); (Transfer.dischargeProof _ _ _ fi _ q4 q24 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q25 :)
      exact Transfer.doneClose _ _ q27); clear fi; intro capture fi capture)
  infer_instance

/-- Few enough files for simultaneous choice (bound log-cardinality). -/
theorem few (p : Job m) : hcard (File p) ≤ tinyHorizon := by
  apply tiny_of_cloud
  -- double page size log controls
  have b : (hcard p.tests : ℝˢ) * (2 * hlog (Ej 19)) ≤ Slack 2 := by (set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1
                                                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                      let q3 := 2 * hlog (Ej 19)
                                                                      let q4 := hnatCast (hcard p.tests) * q3
                                                                      let q5 := Slack 2
                                                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                      let q9 := Slack 550000000
                                                                      let q10 := Tropic.Step.zero q8
                                                                      have q12 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 q10 q9) (@And.left _ _ (@Slack_growth _))
                                                                        (Tropic.Step.of_zero q8 q9 true q6)
                                                                      let q13 := Tropic.Step.one q8
                                                                      have q14 := Tropic.Step.cmp_link q8 (Scale.v menuScale) q9 q13 (@And.right _ _ (@SlackS_cmp _)) q12
                                                                      let q16 := Tropic.Step.cost q8 (Scale.v menuScale)
                                                                      let q17 := hlog (Q 510000000)
                                                                      let q18 := Q 509999999
                                                                      let q19 : (Hy ℝ) := hnatCast (Qbits 510000000)
                                                                      let q20 := Tropic.Op.sub q8 q19 (hnatCast (Ejbits 19))
                                                                      let q21 := Tropic.Op.sub q8 q19 (2 * q17)
                                                                      let q22 := q19 ^ 19
                                                                      let q23 := q22 * q19
                                                                      let q24 : (Tropic.Basis q8) := { base := 137, env := Tropic.fork q8 13 (Tropic.fork q8 6 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q16) (Tropic.fork q8 1 (fun h =>
                                                                                                         q13) fun h => Scale.v menuScale)) (Tropic.fork q8 4 (Tropic.fork q8 3 (fun h => q5) fun h => hnatCast (hcard p.tests))
                                                                                                         (Tropic.fork q8 5 (fun h => q3) fun h => q4))) (Tropic.fork q8 9 (Tropic.fork q8 7 (fun h => Tropic.Step.cost q8 q17) (Tropic.fork q8 8
                                                                                                         (fun h => q17) fun h => Q 0)) (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => Tropic.Step.cost q8 (Q 0)) fun h => q18)
                                                                                                         (Tropic.fork q8 12 (fun h => Tropic.Step.cost q8 q18) fun h => q9)))) (Tropic.fork q8 20 (Tropic.fork q8 16 (Tropic.fork q8 14
                                                                        (fun h => Tropic.Step.cost q8 q9) (Tropic.fork q8 15 (fun h => 2) fun h => Tropic.Op.sub q8 2 (Scale.v menuScale))) (Tropic.fork q8 18 (Tropic.fork q8 17 (fun h =>
                                                                        Tropic.Op.sub q8 q4 q5) fun h => hlog (Ej 19)) (Tropic.fork q8 19 (fun h => Tropic.Op.sub q8 (hlog (Ej 19)) (hnatCast (Ejbits 19))) fun h => hnatCast (Ejbits 19))))
                                                                        (Tropic.fork q8 23 (Tropic.fork q8 21 (fun h => q20) (Tropic.fork q8 22 (fun h => q19) fun h => 2 * q17)) (Tropic.fork q8 25 (Tropic.fork q8 24 (fun h => q21) fun h =>
                                                                        q22) (Tropic.fork q8 26 (fun h => q23) fun h => Tropic.Op.sub q8 (hnatCast (Ejbits 19)) q23)))) }
                                                                      have q25 := Tropic.spot_intro q8 q24 17 (Tropic.Op.sub q8 q4 q5) 137 rfl rfl
                                                                      have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro q8 q24 3 q5 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 6 q4 137 rfl rfl) (Tropic.Op.subRow q8 q4 q5)
                                                                      have q27 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzNeg _ _ _ q26)
                                                                      have q37 := @Nat.le_of_ble_eq_true (Nat.succ 2) 550000000 rfl
                                                                      have q38 := @Iff.mp _ (¬Tropic.Cmp q8 q9 q5 q13) (@Iff.refl _) (Slack_gap q37)
                                                                      let q39 := Tropic.Step.two q8
                                                                      have q41 := Tropic.spot_intro q8 q24 4 (hnatCast (hcard p.tests)) 137 rfl rfl
                                                                      let q43 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q9 q17) (Q 0)) q18
                                                                      have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl)
                                                                      have q49 := Tropic.Mag.ofUnit _ _ q43 _ (Tropic.Mag.negUnit _ _ _ q48)
                                                                      have q50 := Tropic.spot_intro q8 q24 2 (Scale.v menuScale) 137 rfl rfl
                                                                      have q52 := @Iff.mp _ (¬Tropic.Cmp q8 q18 q9 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                                      have q53 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q48)
                                                                      have q56 := fun (q54 : Tropic.Good q8 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q54)
                                                                      have q61 := fun (q51 : Tropic.Cmp q8 q39 q16 q13) => have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q16 137 rfl rfl) _ _
                                                                        (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) q51 q56 (Tropic.Mag.twoMark q8 q18) :); have q58 := (Tropic.Mag.forceMark _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 0 q16 137 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q53 _ q57) (@Tropic.checked q8 q24 _ 137 rfl rfl) :); have q59 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 13 q9 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) (@And.right _ _ (@SlackS_cmp _)) q12 q58 :);
                                                                        have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 13 q9 137 rfl rfl) q52 q14 _ q59
                                                                        (@Tropic.checked q8 q24 _ 137 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :)
                                                                      have q62 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 0 q16 137 rfl rfl) _ _ q50 (Tropic.Step.cost_ub _ _ q61) q56 (Tropic.Mag.twoMark q8 q43)
                                                                      have q64 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.rscale q8 q24 _ _ (@Tropic.spot_intro q8 q24 15 _ 137 rfl rfl) q13 _
                                                                        (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 16 _ 137 rfl rfl) _ _ q50 _ _
                                                                        (@Tropic.spot_intro q8 q24 15 _ 137 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
                                                                      have q65 := Tropic.spot_intro q8 q24 16 (Tropic.Op.sub q8 2 (Scale.v menuScale)) 137 rfl rfl
                                                                      have q66 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v menuScale))) (Tropic.Op.leSub q8 2 (Scale.v menuScale)) (Scale.two_le (SlackS 550000000))
                                                                      have q69 := fun (q63 : ¬Tropic.Promo q8 true q13 (Scale.v menuScale)) => have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2)))
                                                                        (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q50 q63) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 16))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q65 q66) :);
                                                                        (Tropic.Lin.finish q8 q24 true q13 true (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 1)) 2)))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 16)) (Tropic.Pack.spot (Nat.pow 137 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 15)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 16)))))
                                                                           (Tropic.Lin.plus _ _ _ _ _ q64 _ q67) 1 (@Tropic.checked q8 q24 _ 137 rfl rfl) (Tropic.Step.pos_one q8) :)
                                                                      have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                                                                      have q71 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q18 (@Tropic.Mag.rootMark q8 q43)))
                                                                      have q72 := Tropic.Mag.weak _ _ _ _ _ _ q50 _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (Tropic.Step.cmp_link _ q39 _ _ q70 q14) q71
                                                                      have q73 := Tropic.Mag.plus _ _ _ _ q49 _ (Tropic.Mag.plus _ _ _ _ q62 _ q72)
                                                                      have q74 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q24 0 q16 137 rfl rfl) _ q73 (@Tropic.checked q8 q24 _ 137 rfl rfl)
                                                                      have q76 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q18 (@Tropic.Mag.rootMark q8 q43)))
                                                                      have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 7 _ 137 rfl rfl) q76
                                                                      have q81 := fun (q79 : Tropic.Good q8 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q10 q17) (@And.left _ _ (@logQ_large _))
                                                                        (Tropic.Step.of_zero q8 q17 true q79)
                                                                      have q82 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 7 _ 137 rfl rfl) (Tropic.Step.cost_lb q8 q17) q81
                                                                        (Tropic.Mag.twoMark q8 q43)
                                                                      have q85 := Tropic.spot_intro q8 q24 18 (hlog (Ej 19)) 137 rfl rfl
                                                                      have q86 := Tropic.Op.scaleMul q8 2 (hlog (Ej 19)) q3 1 2 rfl (Tropic.Op.castRow q8 2)
                                                                      have q87 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q24 5 q3 137 rfl rfl) _ _ q85 _ _ q86
                                                                      have q88 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q87) _ (@Tropic.Lin.rzTimes q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _
                                                                        (@Tropic.spot_intro q8 q24 19 _ 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 20 _ 137 rfl rfl) _ _ q85 (@Tropic.Op.subRow q8 _ _)) 2)
                                                                      have q89 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q20 _ (@Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q8 q24 20 _ 137 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) (@Tropic.Op.subRow q8 q19 _))) 2
                                                                      have q90 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.rscale q8 q24 _ _ (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q17 _
                                                                        (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) 1 2 (@Tropic.Op.scaleMul q8 _ q17 _ 1 2 rfl (Tropic.Op.castRow q8 2)))) 2
                                                                      have q91 := Tropic.Lin.rzPlus _ _ _ q90 _ (@Tropic.Lin.rzTimes q8 q24 _ (@Tropic.Lin.radd q8 q24 q21 _ (@Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) (@Tropic.Op.subRow q8 q19 _)) 2)
                                                                      have q92 := Tropic.Lin.rzPlus _ _ _ q88 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q91)
                                                                      have q93 := Tropic.spot_intro q8 q24 19 (Tropic.Op.sub q8 (hlog (Ej 19)) (hnatCast (Ejbits 19))) 137 rfl rfl
                                                                      have q94 := Tropic.Op.leSub q8 (hlog (Ej 19)) (hnatCast (Ejbits 19))
                                                                      have q95 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (hlog (Ej 19)) (hnatCast (Ejbits 19)))) q94 (@And.left _ _ (@log_Ej_trigger _))
                                                                      have q96 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 19))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q93 q95) 2
                                                                      have q97 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q92) _ q96
                                                                      have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q8 q24 _ _ (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q17 _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) 1 2
                                                                        (@Tropic.Op.scaleMul q8 _ q17 _ 1 2 rfl (Tropic.Op.castRow q8 2))) _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.radd q8 q24 q21 _
                                                                        (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 22 q19 137 rfl rfl)
                                                                        (@Tropic.Op.subRow q8 q19 _)))
                                                                      have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q8 q24 _ (@Tropic.Lin.radd q8 q24 _ _ (@Tropic.spot_intro q8 q24 27 _ 137 rfl rfl) q23 _
                                                                        (@Tropic.spot_intro q8 q24 26 q23 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 20 _ 137 rfl rfl) (@Tropic.Op.subRow q8 _ q23)) _ (@Tropic.Lin.radd q8 q24 q20 _
                                                                        (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 20 _ 137 rfl rfl) q19 _ (@Tropic.spot_intro q8 q24 22 q19 137 rfl rfl)
                                                                        (@Tropic.Op.subRow q8 q19 _))) _ q105
                                                                      have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q24 _ (@Tropic.Lin.rscale q8 q24 _ _ (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q17 _
                                                                        (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) 1 2 (@Tropic.Op.scaleMul q8 _ q17 _ 1 2 rfl (Tropic.Op.castRow q8 2)))) _ (@Tropic.Lin.radd q8 q24 q21 _
                                                                        (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 23 _ 137 rfl rfl) q19 _ (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl)
                                                                        (@Tropic.Op.subRow q8 q19 _))
                                                                      have q120 := @Iff.mp _ (Tropic.Good q8 true true q21) (@Tropic.Op.leSub q8 q19 _) (@And.right _ _ (@Qbits_cmp _))
                                                                      have q121 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) q120
                                                                      have q135 := @Iff.mp _ (¬Tropic.Cmp q8 q17 (Q 0) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@logQ_large _)))
                                                                      have q136 := Tropic.spot_intro q8 q24 10 (Tropic.Step.cost q8 (Q 0)) 137 rfl rfl
                                                                      have q137 := Tropic.Mag.marked _ _ _ _ _ q136 (@Tropic.Mag.rightMark q8 q43 _ _ (@Tropic.Mag.leftMark q8 q43 _ q18 (@Tropic.Mag.rootMark q8 q43)))
                                                                      have q138 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 9 (Q 0) 137 rfl rfl) _ _ q136 (Tropic.Step.cost_lb q8 (Q 0)) (Tropic.Step.cmp_z _ _ _ _ q135)
                                                                        (Tropic.Mag.twoMark q8 q43)
                                                                      have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q48) _ (Tropic.Mag.plus _ _ _ _ q137 _ q138)
                                                                      have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 9 (Q 0) 137 rfl rfl) q135 q14 _ q139
                                                                        (@Tropic.checked q8 q24 _ 137 rfl rfl)
                                                                      have q141 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q24 12 _ 137 rfl rfl) (@Tropic.Mag.rightMark q8 q43 _ q18 (@Tropic.Mag.rootMark q8 q43))
                                                                      have q142 := @Nat.le_of_ble_eq_true (Nat.succ 0) 509999999 rfl
                                                                      have q143 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 0) q18 q13) (@Iff.refl _) (Q_gap q142)
                                                                      have q144 := Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 11 q18 137 rfl rfl) _ _ (@Tropic.spot_intro q8 q24 12 _ 137 rfl rfl) (Tropic.Step.cost_lb q8 q18)
                                                                        (Tropic.Step.cmp_z _ _ _ _ q143) (Tropic.Mag.twoMark q8 q43)
                                                                      have q145 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q48) _ (Tropic.Mag.plus _ _ _ _ q141 _ q144)
                                                                      have q146 := Tropic.checked q8 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 1))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 12))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 137 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 11))))))) 137 rfl rfl
                                                                      have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 11 q18 137 rfl rfl) q143 q14 _ q145 q146
                                                                      have q149 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q48) _ (@Tropic.Mag.plus q8 q24 q43 _ (@Tropic.Mag.marked q8 q24 q43 q9 _
                                                                        (@Tropic.spot_intro q8 q24 14 _ 137 rfl rfl) q71) _ (@Tropic.Mag.weak q8 q24 q43 q39 q9 _ (Tropic.spot_intro q8 q24 13 q9 137 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q8 q24 14 _ 137 rfl rfl) (@Tropic.Step.cost_lb q8 q9) q12 (Tropic.Mag.twoMark q8 q43)))
                                                                      have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 13 q9 137 rfl rfl) q52 q14 _ q149
                                                                        (@Tropic.checked q8 q24 _ 137 rfl rfl)
                                                                      have q155 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 _ q23) (@And.left _ _ (@Ejbits_trigger _)))
                                                                      have q156 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q8 q24 27 _ 137 rfl rfl) q155
                                                                      have q159 := fun (q157 : ¬Tropic.Good q8 true false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q8 true true q17) (Tropic.Op.ltNot q8 q10 q17) (@And.left _ _ (@logQ_large _))
                                                                        (Tropic.Step.sign_cover _ _ q157)
                                                                      have q160 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) (Classical.byContradiction q159)
                                                                      have q161 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 137 8)) q160 2
                                                                      have q166 := @Iff.mp _ (Tropic.Good q8 true true q20) (Tropic.Op.leSub q8 q19 (hnatCast (Ejbits 19))) (@And.left _ _ (@And.right _ _ (@Ejbits_trigger _)))
                                                                      have q173 := Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) (trop_hnatCast (Qbits 510000000))
                                                                      have q195 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) q120
                                                                      have q196 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 24))) q195 2
                                                                      have q206 := Tropic.checked q8 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 1))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 4)) (Tropic.Pack.spot (Nat.pow 137 5))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 137 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 4))))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 137 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 3)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 137 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 5)))))))) 137 rfl rfl
                                                                      have q210 := fun (q1 : ¬q4 ≤ q5) => have q31 := (fun (q29 : ¬Tropic.Good q8 true false (Tropic.Op.sub q8 q4 q5)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q4 q5)
                                                                        (@Tropic.Step.sign_cover q8 _ q29)) :); have q32 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q25 (Classical.byContradiction q31) :); have q35 := (fun
                                                                        (q15 : ¬Tropic.Promo q8 true q5 q4) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q24 6 q4 137 rfl rfl) q15 :);
                                                                        have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 6))) q28 (Tropic.Pack.spot (Nat.pow 137 17)) q32 :);
                                                                        (Tropic.Lin.finish q8 q24 true q5 true (Tropic.Pack.spot (Nat.pow 137 3)) (@Tropic.spot_intro q8 _ 3 q5 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 17)) (Tropic.Pack.spot (Nat.pow 137 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 6)))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 6))) (Tropic.Pack.spot (Nat.pow 137 17)))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q33) 0
                                                                        (@Tropic.checked q8 q24 _ 137 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q10 q5) (@And.left _ _ (@Slack_growth _))) :) :); have q36 := (Tropic.Step.promo_cmp _ _ _ _
                                                                        (Classical.byContradiction q35) :); have q40 := (Tropic.Step.cmp_link _ q39 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q38) :); have q42 := (Tropic.Mag.ofMul _ _ _ _ q41 _ _
                                                                        (Tropic.spot_intro q8 q24 5 q3 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 6 q4 137 rfl rfl) (@Eq.refl (Hy ℝ) q4) q40 :); have q47 := (fun
                                                                        (q44 : Tropic.Good q8 false false (hnatCast (hcard p.tests))) => have q45 := (Tropic.Step.prod_left q8 (hnatCast (hcard p.tests)) q3 q4 rfl q44 :);
                                                                        (Tropic.Step.cmp_link _ q39 _ _ q36 (Tropic.Step.cmp_z _ _ _ _ q38) q45 :) :); have q75 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _
                                                                        (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) (@count_size _ qi1 m p) q47 q74 :); have q78 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _
                                                                        (Tropic.Mag.plus _ _ _ _ q75 _ q77) :); have q83 := (Tropic.Mag.weak _ _ _ q39 _ _ (Tropic.spot_intro q8 q24 3 q5 137 rfl rfl) _ _
                                                                        (Tropic.spot_intro q8 q24 6 q4 137 rfl rfl) q36 (Tropic.Step.cmp_z _ _ _ _ q38) (Tropic.Mag.twoMark q8 q43) :); have q102 := (fun
                                                                        (q99 : Tropic.Good q8 false false q3) => have q100 := (Tropic.Step.prod_right q8 (hnatCast (hcard p.tests)) q3 q4 rfl q99 :); (Tropic.Step.cmp_link _ q39 _ _ q36
                                                                        (Tropic.Step.cmp_z _ _ _ _ q38) q100 :) :); have q190 := (fun (q98 : Tropic.Cmp q8 q39 q3 q20) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 5 q3 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) q98 q102 (Tropic.Mag.twoMark q8 q43) :); have q152 := (fun
                                                                        (q107 : Tropic.Cmp q8 q39 q20 q23) => have q111 := (fun (q108 : Tropic.Good q8 false false q19) => have q109 := (Tropic.Step.prod_left q8 q22 q19 q23 rfl (@Iff.mpr _ _
                                                                        (@Tropic.Step.pow_zero_link q8 q19 q22 18 rfl) q108) :); (Tropic.Step.cmp_link _ _ _ _ q107 (Tropic.Step.cmp_link _ _ _ _ q98 q102) q109 :) :);
                                                                        have q112 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 25 q22 137 rfl rfl) _ rfl q111 :);
                                                                        have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q24 q43 _ (@Tropic.Mag.ofMul q8 q24 q22 _ (Tropic.spot_intro q8 q24 25 q22 137 rfl rfl) q19 _
                                                                        (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) q23 _ (Tropic.spot_intro q8 q24 26 q23 137 rfl rfl) rfl (@Tropic.Step.cmp_link q8 q39 q20 q23 q107
                                                                        (Tropic.Step.cmp_link _ _ _ _ q98 q102)))) _ (Tropic.Mag.times _ _ _ _ q77 20) :); have q114 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q43 _ q112) _ q113 :);
                                                                        have q115 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _ q75) _ q114 :); have q127 := (fun
                                                                        (q124 : Tropic.Good q8 true true q19) => have q125 := (Tropic.Step.prod_left q8 q22 q19 q23 rfl (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q8 q19 q22 18 rfl)
                                                                        (@Tropic.Step.sign_zero q8 q19 (@trop_hnatCast _) q124)) :); (Tropic.Step.cmp_link _ _ _ _ q107 (Tropic.Step.cmp_link _ _ _ _ q98 q102) q125 :) :); have q129 := (fun
                                                                        (q116 : ¬Tropic.Cmp q8 q39 q19 q17) => have q118 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) q116 :);
                                                                        have q119 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8))) q118 2 :); have q122 := (Tropic.Lin.plus _ _ _ _ _ q119 (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 137 24))) q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q117) _ q122 :);
                                                                        (Tropic.Lin.finish q8 q24 true q19 true (Tropic.Pack.spot (Nat.pow 137 22)) (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 137 8)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 24)) (Tropic.Pack.spot (Nat.pow 137 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 137 22))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8))) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 137 24))))) q123 0 (@Tropic.checked q8 q24 _ 137 rfl rfl) q127 :) :); have q130 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 22 q19 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) (Classical.byContradiction q129) q111 (Tropic.Mag.twoMark q8 q43) :);
                                                                        have q131 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 26 q23 137 rfl rfl) q107
                                                                        (Tropic.Step.cmp_link _ _ _ _ q98 q102) (Tropic.Mag.twoMark q8 q43) :); have q132 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q130 20) _ q131 :);
                                                                        have q133 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q24 q43 _ (@Tropic.Mag.times q8 q24 q43 _ q82 20) _ q83) _ (Tropic.Mag.plus _ _ _ _ q103 _ q132) :);
                                                                        have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q5 137 rfl rfl) q38 q14 _
                                                                        (Tropic.Mag.plus _ _ _ _ q115 _ q133) (@Tropic.checked q8 q24 _ 137 rfl rfl) :); have q148 := (Tropic.Mag.joinOut _ _ _ _
                                                                        (Tropic.Mag.joinOut _ _ _ _ q134 q140) q147 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q148 q150) :) :);
                                                                        have q153 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 26 q23 137 rfl rfl) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (Tropic.Lin.ofZero _ _ true q20 _ q106) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 26))) q153 :); have q168 := (fun (q165 : Tropic.Good q8 true false q20) =>
                                                                        Tropic.Step.cmp_link _ _ _ _ q98 q102 (Tropic.Step.sign_zero _ _ q165 q166) :); have q170 := (fun (q104 : ¬Tropic.Cmp q8 q39 q20 q21) =>
                                                                        have q162 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) q104 :); have q163 := (Tropic.Lin.plus _ _ _ _ _ q161
                                                                        (Tropic.Pack.spot (Nat.pow 137 24)) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 27))) q156 _ q163 :);
                                                                        (Tropic.Lin.finish q8 q24 true q20 false (Tropic.Pack.spot (Nat.pow 137 21)) (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 27)) (Tropic.Pack.spot (Nat.pow 137 26))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 137 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 21)) (Tropic.Pack.spot (Nat.pow 137 20))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 137 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 23)) 1) (Tropic.Pack.swap
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 8)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 24)) (Tropic.Pack.spot
                                                                        (Nat.pow 137 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 22))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 26)))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 27))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 8)) 2) (Tropic.Pack.spot (Nat.pow 137 24)))))
                                                                        (Tropic.Lin.plus _ _ _ _ _ q154 _ q164) 0 (@Tropic.checked q8 q24 _ 137 rfl rfl) q168 :) :); have q171 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_link _ _ _ _ q98 q102)
                                                                        (Tropic.Mag.twoMark q8 q43) :); have q180 := (fun (q178 : Tropic.Good q8 true false q21) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170)
                                                                        (Tropic.Step.cmp_link _ _ _ _ q98 q102) (Tropic.Step.sign_zero _ _ q178 q120) :); have q182 := (fun (q172 : ¬Tropic.Cmp q8 q39 q21 q17) =>
                                                                        have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) q172 :); have q175 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 137 8))) q174 2 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 137 22)) q173 _ q175 :);
                                                                        have q177 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q24 _ q21 _ q117) _ q176 :); (Tropic.Lin.finish q8 q24 true q21 false (Tropic.Pack.spot (Nat.pow 137 24))
                                                                        (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                        (Nat.pow 137 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 8)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 137 24)) (Tropic.Pack.spot (Nat.pow 137 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 22))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 22))
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8))) 2))) q177 0 (@Tropic.checked q8 q24 _ 137 rfl rfl) q180 :) :);
                                                                        have q183 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q170) (Tropic.Step.cmp_link _ _ _ _ q98 q102) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 24 q21 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) (Classical.byContradiction q182) q183 (Tropic.Mag.twoMark q8 q43) :);
                                                                        have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q83 _ q103) _ (Tropic.Mag.plus _ _ _ _ q171 _ q184) :); have q186 := (Tropic.Mag.plus _ _ _ _
                                                                        (@Tropic.Mag.plus q8 q24 q43 _ (@Tropic.Mag.plus q8 q24 q43 _ (Tropic.Mag.ofUnit _ _ q43 _ q42) _ q75) _ (@Tropic.Mag.plus q8 q24 q43 _ q77 _ q82)) _ q185 :);
                                                                        have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q5 137 rfl rfl) q38 q14 _ q186
                                                                        (@Tropic.checked q8 q24 _ 137 rfl rfl) :); have q188 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q187 q140) q147 :); (Tropic.Mag.finish _ _
                                                                        (Tropic.Mag.joinOut _ _ _ _ q188 q150) :) :); have q191 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q24 21 q20 137 rfl rfl) q190 :);
                                                                        have q192 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 137 21)) q191 2 :); have q201 := (fun (q198 : Tropic.Good q8 true true q3) =>
                                                                        have q199 := (Tropic.Step.prod_sign q8 (hnatCast (hcard p.tests)) q3 q4 rfl false true (trop_hnatCast (hcard p.tests)) q198 :); (Tropic.Step.promo_sign _ _ _ _
                                                                        (Classical.byContradiction q35) q199 :) :); have q203 := (fun (q84 : ¬Tropic.Cmp q8 q39 q3 q17) => have q193 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                        (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) q84 :); have q194 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8))) q193 4 :);
                                                                        have q197 := (Tropic.Lin.plus _ _ _ _ _ q192 _ (Tropic.Lin.plus _ _ _ _ _ q194 _ q196) :); (Tropic.Lin.finish q8 q24 true q3 true (Tropic.Pack.spot (Nat.pow 137 5))
                                                                        (Tropic.spot_intro q8 q24 5 q3 137 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 18)) 2)))) (Tropic.Pack.times
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 19)) (Tropic.Pack.spot (Nat.pow 137 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 18)))) 2))
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 21)) (Tropic.Pack.spot (Nat.pow 137 20)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 22))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                        (Tropic.Pack.spot (Nat.pow 137 23)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 8)) 2)))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 137 24)) (Tropic.Pack.spot (Nat.pow 137 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 22)))) 2))))
                                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 137 21)) 2)
                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 137 8))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 137 24))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q197) 0 (@Tropic.checked q8 q24 _ 137 rfl rfl) q201 :) :); have q204 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 5 q3 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 8 q17 137 rfl rfl) (Classical.byContradiction q203) q102 (Tropic.Mag.twoMark q8 q43) :);
                                                                        have q205 := (Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q83 _ q204) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (Tropic.spot_intro q8 q24 1 q13 137 rfl rfl) _ _ (Tropic.spot_intro q8 q24 3 q5 137 rfl rfl) q38 q14 _ (Tropic.Mag.plus _ _ _ _ q78 _ q205) q206 :);
                                                                        have q208 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q140) q147 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q208 q150) :)
                                                                      exact Classical.byContradiction q210)
  have fi := z.G.small_hFinite p.tests
  have bp := Ej_two_le 19
  unfold Ej at b bp
  unfold File Cloud
  generalize EjN 19 = N at *
  (suffices q0 : ∀ (capture : Type), (Finite capture) → ∀ (x12 : ℕ), ∀ (x13 : ℝ), (Nat.cast (Nat.card capture) * (Nat.cast (nat_lit 2) * Real.log (Nat.cast x12)) ≤ x13) → (@LE.le ℝ _ (Nat.cast (nat_lit 2)) (Nat.cast x12)) → @LE.le ℝ _
     (@Nat.cast ℝ _ (@Nat.card (capture → @Fin (@HAdd.hAdd ℕ ℕ ℕ _ x12 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) (Real.exp x13) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := p.tests
      let q12 := fixed ℝ
      let q13 := Slack 2
      let q14 := hcard q4
      let q15 : (Hy ℝ) := hnatCast q14
      have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q17 := 2 * hlog (hnatCast N)
      have q23 := @instMulHy._proof_1 ℝ Real.instMul 2 (hlog (hnatCast N))
      let q44 := Arr q4 (HFin (N + 1))
      let q45 := hcard q44
      have q74 := fun (q1 : ShelfModel.Stage) => have q72 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4 q2) => have q5 := (Transfer.tr_fact (IsHFinite q4) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q71 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Type)
        (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q4) _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i => Nat.card (q2 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q19 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast q14) _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q15 _ (fun i => Nat.cast (Nat.card (q2 (q6.run i)))) (@Transfer.Prog.models_empty q6.stage) q21 :);
        have q24 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q6.stage) (@Transfer.tr_std q6.stage ℝ (Nat.cast 2)) :); have q69 := (fun (q8 : ShelfModel.Sample → ℕ)
        (q9 : Rep q6.stage N q8) => have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q8 (@Transfer.Prog.models_empty q6.stage) q9 :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hnatCast N) _ (fun i => Nat.cast (q8 i)) (@Transfer.Prog.models_empty q6.stage) q26 :);
        have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 (hnatCast N)) _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hlog (hnatCast N)) _ (fun i => Real.log (Nat.cast (q8 i))) q24 q28 :);
        have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q17 _ (fun i => Nat.cast 2 * Real.log (Nat.cast (q8 i))) q22 (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q29) :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instMulHy._proof_1 ℝ Real.instMul q15 q17) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (q15 * q17) _ (fun i => Nat.cast (Nat.card (q2 (q6.run i))) * (Nat.cast 2 * Real.log (Nat.cast (q8 i))))
        (@Transfer.Prog.models_empty q6.stage) q31 :); have q67 := (fun (q10 : ShelfModel.Sample → ℝ) (q11 : Rep q6.stage q13 q10) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ q10 q32 q11 :);
        have q34 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q33 :); have q66 := (fun (q35 : Reidx q6.stage) (q36 : ∀ (i : ShelfModel.Sample), Nat.cast (Nat.card (q2 (q6.run (q35.run i)))) * (Nat.cast 2 * Real.log (Nat.cast
        (q8 (q35.run i)))) ≤ q10 (q35.run i)) => have q37 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q35.stage) (@Transfer.tr_std q35.stage ℝ (Nat.cast 2)) :);
        have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q8 (q35.run i)) (@Transfer.Prog.models_empty q35.stage) (Rep.reidx q9 q35) :); have q39 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hnatCast N) _ (fun i => Nat.cast (q8 (q35.run i))) q37 q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q40 :); have q65 := (fun (q42 : Reidx q35.stage) (q43 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast (q8 (q35.run (q42.run i))))) => have q46 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) (GermKit.U.standard Type) _ q4 _ (fun i => q2 (q6.run (q35.run (q42.run i)))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q35) q42) :); have q47 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instAddHy._proof_1 ℕ instAddNat N 1) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ N _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ N _ (Rep.reidx q9 q35) q42))
        (@Transfer.tr_std _ ℕ _)) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (N + 1) _ (fun i => q8 (q35.run (q42.run i)) + 1) (@Transfer.Prog.models_empty q42.stage) q47 :);
        have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (N + 1)) _ (fun i => Fin (q8 (q35.run (q42.run i)) + 1)) q46 q49 :);
        have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q44 _ (fun i => q2 (q6.run (q35.run (q42.run i))) → Fin (q8 (q35.run
        (q42.run i)) + 1)) (@Transfer.Prog.models_empty q42.stage) q51 :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 q44) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q45 _ (fun i =>
        Nat.card (q2 (q6.run (q35.run (q42.run i))) → Fin (q8 (q35.run (q42.run i)) + 1))) (@Transfer.Prog.models_empty q42.stage) q53 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q45) _ q54 :);
        have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hnatCast q45) _ (fun i => Nat.cast (Nat.card (q2 (q6.run (q35.run (q42.run i))) → Fin (q8 (q35.run (q42.run i)) + 1)))) (@Transfer.Prog.models_empty q42.stage) q55 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ q13 _ (fun i => q10 (q35.run (q42.run i))) (@Transfer.Prog.models_empty q42.stage) (Rep.reidx (Rep.reidx q11 q35) q42) :); have q58 := (Transfer.Prog.rep_read _ _ _ _ _
        (hexp._proof_1 q13) _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q12 _ (hexp q13) _ (fun i => Real.exp (q10 (q35.run (q42.run i)))) q56 q58 :); have q60 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q59 :); have q63 := (fun (q61 : ShelfModel.Sample) => q0 _ (q7 (q35.run (q42.run q61))) _ _ (q36 (q42.run q61)) (q43 q61) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q60 q63) :) :);
        (Transfer.dischargeProof _ _ _ bp _ q41 q65 :) :); (Transfer.dischargeProof _ _ _ b _ q34 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6.stage Type ℝ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q6.stage Type ℕ) q69 :) :); (Transfer.dischargeProof _ _ _ fi _ q5 q71 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q72 :)
      exact Transfer.doneClose _ _ q74); clear fi N b bp; intro capture fi N capture b bp)
  rw [Nat.card_fun,Nat.card_fin,Nat.cast_pow]
  push_cast at *
  have e : ((N:ℝ)+1) ≤ (N:ℝ)^2 := by nlinarith only [bp]
  calc
    _ ≤ ((N:ℝ)^2) ^ _ := pow_le_pow_left₀ (by positivity) e _
    _ ≤ _ := by
      rw [← Real.log_le_log_iff (by positivity) (Real.exp_pos _),
        Real.log_pow,Real.log_pow,Real.log_exp]
      simpa using b

instance (p : Job m) : Testable (File p) := testable_of_tiny inferInstance (few p)

/-- Legal slip table for a deck: use Browsable choice against `loss`. -/
theorem sessions (g : ∀ d : Menu p, d.Delivery t) (d : Deck p) :
    ∃ x : File p → p.Slip t Pad, Legal x ∧ ∀ c, Fair (d c) (x c) := by
  obtain ⟨x,l,h⟩ := Browsable.choose (hl := by exact fun I => plot_fun fun J r x a => Plot.app (legal_loss J) (Plot.app (legal_ieval_const d J) ‹Plot x›)) (Slip.browsable (p:=p) (t:=t) (I:=Pad))
    inferInstance (few p) (fun c => loss (d c)) (fun c => yields (d c) (g (d c)))
    (ε:=1/tier z 9) (by (set_option backward.isDefEq.respectTransparency false in
                         rename_i qi1
                         have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 50 rfl)
                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                         let q5 := Ej 9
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
                         have q16 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 9 rfl)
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
                         let q37 := Tropic.Op.inv q4 q9
                         have q38 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) _ _ (Tropic.Op.divRow q4 q6 q9)
                           (Tropic.Op.oneRow q4)
                         have q39 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))
                         have q40 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q4) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 (@Eq.refl Bool true)
                         have q41 := Tropic.X.NF.scale q4 q37 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 9))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                           (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                           (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) 0 1 0 0 (@Eq.refl Bool true) q38 (Tropic.X.NF.atom q4 q37) q40
                         have q43 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q44 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         let q47 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q49 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q50 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q51 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q52 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q50 q51
                         have q53 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 q5 q9) (Tropic.X.NF.atom q4 q5) (Tropic.X.NF.atom q4 q9) q52
                         have q55 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q56 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q4))
                         have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q55 q50 q56
                         have q58 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q59 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q50 q58
                         have q61 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q11)) (Tropic.Op.eqSub q4 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                         have q62 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q63 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q64 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q62 q63
                         have q65 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q11) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q11) q64
                         have q66 := Tropic.X.D.good _ _ q11 _ _ _ q65 (Tropic.Step.of_zero _ _ false q61)
                         have q67 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                         have q68 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q67 q63
                         have q69 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q4 (Ej 0) q5) (Tropic.X.NF.atom q4 (Ej 0)) (Tropic.X.NF.atom q4 q5) q68
                         have q70 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) q5)) (Tropic.Op.leSub q4 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
                         have q71 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                         have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q4) _ _ _ _ _ _ _ q67 q71 q56
                         have q73 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q69 q70) q72
                         have q74 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q75 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q71 q74
                         have q76 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4))))
                         have q77 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q75 q76
                         have q78 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                           (Tropic.X.NF.setup q4))))
                         have q79 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q4) _ _ _ _ _ q67 q78
                         have q87 := fun (q85 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _))
                           (Tropic.Step.of_zero q4 q11 true q85)
                         have q88 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ (@Tropic.Mag.negUnit q4 _ _ (@Tropic.Mag.ofOne q4 _ _ q24))
                         have q89 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 5 q12 9 rfl rfl
                         have q90 := Tropic.Mag.scaleLB _ _ (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Ej 0) q5) (Scale.v z.G)) _ _ q89
                         have q94 := fun (q92 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q92)
                         have q97 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) 6 q11 9 rfl rfl
                         have q98 := @Iff.mp _ (¬Tropic.Cmp q4 q18 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                         have q99 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q6) (Tropic.fork q4 1 (fun h => q5) fun h => Tropic.Step.cost q4 q5)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                           Ej 50) fun h => q10) (Tropic.fork q4 5 (fun h => q12) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 9 5)))))) 9 rfl rfl
                         have q101 := fun (q91 : Tropic.Cmp q4 q18 q12 q6) => have q95 := (Tropic.Mag.weak _ _ _ _ _ _ q89 _ _ q24 q91 q94 (Tropic.Mag.rootMark q4 q18) :); have q96 := (Tropic.Mag.plus _ _ _ _
                           (@Tropic.Mag.weak q4 _ q18 q18 q11 _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) q12 _ q89 (@Tropic.Step.cost_lb q4 q11) q87 (@Tropic.Mag.rootMark q4 q18)) _ q95 :);
                           have q100 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q97 q98 q8 _ q96 q99 :); (Tropic.Mag.finish _ _ q100 :)
                         have q102 := Tropic.Mag.weak _ _ _ q18 _ _ q89 _ _ (@Tropic.spot_intro q4 _ 6 q11 9 rfl rfl) (Tropic.Step.cost_ub _ _ q101) q94 q20
                         have q107 := fun (q1 : ¬0 < 1 / tier z 9) => have q36 := (fun (q34 : @Not (@Tropic.Good q4 true true (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1)
                           (Scale.R.val (tier z 9))))) => q1 (@Iff.mpr _ _ (@RTrop.lt _ _ _) (@Iff.mpr _ _ (@Tropic.Op.ltNot q4 _ _) q34)) :); have q42 := (Tropic.X.D.good _ _ q37 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4)
                           (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q37 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) q41 (Classical.byContradiction q36) :); have q45 := (Tropic.X.D.doneNeg _ _ _ _ _
                           (Tropic.X.D.negate _ _ _ _ _ q42 q43) (Tropic.X.NF.atom q4 q37) q44 :); have q46 := (Iff.mp (@Tropic.Step.inv_good q4 q9 _ rfl _ _) q45 :); have q48 := (Tropic.X.D.good q4 true q11 true q9 (@Cash.Proof.leaf (Hy ℝ)
                           (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) q47) (Tropic.X.NF.atom q4 q9) q46 :); have q83 := (fun (q33 : ¬Tropic.Promo q4 true q11 q10) => have q54 := (Tropic.X.D.lack q4 q11 true q10 (@Cash.Proof.node (Hy ℝ)
                           (Tropic.X.NF.setup q4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q4) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q4)))) (@Cash.Proof.leaf
                           (Hy ℝ) (Tropic.X.NF.setup q4) (⟨0, 1, 0⟩) q47)) q53 q33 :); have q60 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q48 q49) (Tropic.X.D.negate _ _ _ _ _ q54 q57) q59 :);
                           have q80 := (Tropic.X.D.plus _ _ _ _ _ _ q60 (Tropic.X.D.plus _ _ _ _ _ _ q66 q73 q77) q79 :); have q81 := (Tropic.X.D.doneNeg _ _ _ _ _ q80 (Tropic.X.NF.atom q4 q11) q62 :); (@Iff.mp (0 < q11)
                           (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Q_large _)) q81 :) :); have q84 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q83) :);
                           have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.weak q4 _ _ q18 q11 _ q97 q10 _ (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) q84 q87 q20) :); have q104 := (Tropic.Mag.plus _ _ _ _
                           (Tropic.Mag.plus _ _ _ _ q88 _ q90) _ q103 :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 q10 9 rfl rfl) _ _ q24 q32 (Tropic.Step.cmp_link _ q18 _ _ q84 q87) _ q104
                           (@Tropic.checked q4 _ _ 9 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q105) :)
                         exact Classical.byContradiction q107))
  exact ⟨x,l,fun c => fair (d c) _ (by exact fun I => Plot.app (l I) (legal_auto c I)) (h c)⟩

set_option maxHeartbeats 4000000 in
/-- Approachability applied on representative pay table; cumulative pay
  per test low compared to width guaranteed across the rounds. -/
theorem rounds {d : Deck p} (h : Strategy d) {x : File p → p.Slip t Pad}
    (l : Legal x) (g : ∀ c, Fair (d c) (x c)) :
    ∃ c : Round ⟶ᵢ File p, ∀ j, Scale.sum (fun i => (x (c i)).pay j) ≤
      tier z 10 / tier z 9 := by
  obtain ⟨u,lu,a⟩ := Legal.approxRes2 (f := fun c j => (x c).pay j) (by exact fun I => plot_fun fun J r x_1 a => plot_fun fun J_1 r x_2 a => Plot.app (Plot.app (Slip.legal_pay J_1) (Plot.app (l J_1) (Plot.app (Plot.asLegal ‹Plot x_1› J_1)
                                                                          (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) ‹Plot x_2›) (by exact fun I => plot_fun fun J r x a => legal_auto p.tests J)
  obtain ⟨u,rfl⟩ := lu.internal
  have k c j : |u c j| ≤ Ej 8 := by (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1
                                     let q2 := ieval (ieval u c) j
                                     let q3 := |q2|
                                     let q4 := Ej 8
                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                     let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                     have q8 := @instSmallGPad _ qi1
                                     let q9 := Scale.R.val (Slip.pay (x c) j)
                                     let q11 := Q 510000000
                                     have q12 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q13 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Ej 0) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q14 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q12 q13
                                     have q15 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (Ej 0) q4) (Tropic.X.NF.atom q7 (Ej 0)) (Tropic.X.NF.atom q7 q4) q14
                                     have q16 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q4)) (Tropic.Op.leSub q7 (Ej 0) q4) (@And.left _ _ (@Ej_trigger _))
                                     have q17 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q18 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7))
                                     have q19 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q12 q17 q18
                                     have q20 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q15 q16) q19
                                     have q21 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Ej 0) q11)) (Tropic.Op.eqSub q7 (Ej 0) q11) (And.left (And.right (Ej_trigger 7)))
                                     have q22 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q23 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q22 q13
                                     have q24 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (Ej 0) q11) (Tropic.X.NF.atom q7 (Ej 0)) (Tropic.X.NF.atom q7 q11) q23
                                     have q25 := Tropic.X.D.good _ _ q11 _ _ _ q24 (Tropic.Step.of_zero _ _ false q21)
                                     have q26 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q27 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q28 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                       (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11
                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
                                     have q29 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q27 q26 q28
                                     have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q32 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q33 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q12 q32
                                     have q37 := fun (q10 : ¬Tropic.Promo q7 true q11 q4) => have q31 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q11 _ q4 _ (Tropic.X.NF.atom q7 q4) q10) q30 :);
                                       have q34 := (Tropic.X.D.plus _ _ _ _ _ _ q31 (Tropic.X.D.plus _ _ _ _ _ _ q20 q25 q29) q33 :); have q35 := (Tropic.X.D.doneNeg _ _ _ _ _ q34 (Tropic.X.NF.atom q7 q11) q22 :);
                                       (@Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q11) (@And.left _ _ (@Q_large _)) q35 :)
                                     let q39 := Tropic.Step.two q7
                                     let q40 := Tropic.Op.sub q7 q3 q2
                                     have q41 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 8 rfl)
                                     let q42 := Ej 7
                                     let q43 := Tropic.Step.one q7
                                     have q44 := @Iff.mp _ (¬Tropic.Cmp q7 q42 q4 q43) (@Iff.refl _) q41
                                     have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q47 := Tropic.X.NF.sub _ (Tropic.Step.zero q7) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q2) rfl (Tropic.X.NF.atom q7 q2) q46
                                     have q48 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q49 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7))))
                                     have q50 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q48 q49
                                     have q51 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 (Tropic.Op.neg q7 q2)) (Tropic.X.NF.atom q7 q3) q47 q50
                                     have q54 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q55 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q54 q48 q18
                                     have q60 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7))))
                                     have q61 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q12 q60
                                     have q62 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q4) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q4) q61
                                     let q65 := q2 - q9
                                     have q66 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 50 rfl)
                                     have q67 := @Iff.mp _ (¬Tropic.Cmp q7 q4 (Ej 50) q43) (@Iff.refl _) q66
                                     have q68 := Tropic.Step.cmp_link q7 (Scale.v z.G) (Ej 50) q43 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67)
                                     let q69 := Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Ej 0) q42) q4) (Scale.v z.G)
                                     have q70 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q69)
                                     have q71 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q70)
                                     let q72 := Scale.R.val (Scale.res z.G q42)
                                     let q73 := |q9|
                                     let q74 := q42 - q72
                                     have q75 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                           fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) 6 (Tropic.Step.cost q7 q42) 11 rfl rfl
                                     have q76 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 7 rfl)
                                     have q77 := @Iff.mp _ (¬Tropic.Cmp q7 (Ej 0) q42 q43) (@Iff.refl _) q76
                                     have q78 := Tropic.Mag.weak _ _ _ q39 _ _ (@Tropic.spot_intro q7 _ 5 q42 11 rfl rfl) _ _ q75 (Tropic.Step.cost_lb q7 q42) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q7 q69)
                                     have q79 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q75 q71) _ q78
                                     have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 4 q43 11 rfl rfl))) _ q79
                                     have q81 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                           fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) 4 q43 11 rfl rfl
                                     have q82 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                           fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) 5 q42 11 rfl rfl
                                     have q83 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                        fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))) 11 rfl rfl
                                     have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _ q82 q77 q68 _ q80 q83
                                     have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ q69 _ (@Tropic.Mag.ofOne q7 _ _ q81)) _ (@Tropic.Mag.plus q7 _ q69 _ (@Tropic.Mag.marked q7 _ q69 q4 _
                                       (@Tropic.spot_intro q7 _ 7 _ 11 rfl rfl) (@Tropic.Mag.rightMark q7 q69 _ q4 q70)) _ (@Tropic.Mag.weak q7 _ q69 q39 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) _ _
                                       (@Tropic.spot_intro q7 _ 7 _ 11 rfl rfl) (@Tropic.Step.cost_lb q7 q4) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q69)))
                                     have q86 := Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q44 q68 _ q85 (@Tropic.checked q7 _ _ 11 rfl rfl)
                                     have q87 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q86) (@Tropic.Mag.forceOut q7 _ q69 q4 q43 _ q81 _ _ (@Tropic.spot_intro q7 _ 8 _ 11 rfl rfl) q67 q68 _
                                       (@Tropic.Mag.weak q7 _ q69 _ _ _ (@Tropic.spot_intro q7 _ 8 _ 11 rfl rfl) q43 _ q81 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q67) (@Tropic.Mag.rightMark q7 q69 _ _ (Tropic.Mag.rootMark q7 q69)))
                                       (@Tropic.checked q7 _ _ 11 rfl rfl))
                                     have q88 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.G) q43 q65) (@Iff.refl _) (a c j)
                                     have q92 := fun (q64 : Tropic.Promo q7 false q4 q65) => have q89 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q44) :);
                                       have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 10 q65 11 rfl rfl) _ _ q81 q88 q89 _ (@Tropic.Mag.plus q7 _ q69 _ (@Tropic.Mag.strong q7 _ q69 q42 q43 _ q81 q4 _
                                       (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q44 q68) _ (@Tropic.Mag.weak q7 _ q69 q39 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q65 _ (@Tropic.spot_intro q7 _ 10 q65 11 rfl rfl)
                                       (Tropic.Step.promo_cmp _ _ _ _ q64) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q69))) (@Tropic.checked q7 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q90) :)
                                     let q93 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q95 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7))))
                                     have q96 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q95
                                     have q97 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q2 q9) (Tropic.X.NF.atom q7 q2) (Tropic.X.NF.atom q7 q9) q96
                                     have q98 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q99 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1)
                                       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))))
                                     have q100 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q98 q99
                                     have q101 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                       (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩)
                                       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                       (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2
                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q102 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q100 q101
                                     have q104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q105 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q106 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q104 q105
                                     have q107 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q108 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q106 q107
                                     have q109 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                       (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9
                                       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7)))))
                                     have q110 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q108 q46 q109
                                     let q111 := Tropic.Op.neg q7 q9
                                     have q112 := Tropic.X.NF.sub _ (Tropic.Step.zero q7) _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q7)) _ _ (Tropic.Op.negRow q7 q9) rfl (Tropic.X.NF.atom q7 q9) q94
                                     have q113 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     let q114 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q73 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                     have q115 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q114)
                                     have q116 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q113 q115
                                     have q117 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q73 q111) (Tropic.X.NF.atom q7 q73) q112 q116
                                     have q118 := Tropic.X.D.good _ true q4 false _ _ q117 (Tropic.Op.maxY q7 q9 q111)
                                     have q122 := fun (q120 : ¬Tropic.Cmp q7 (Scale.v z.G) q42 q43) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q7 q69 _ _ q87 (@Tropic.Mag.forceOut q7 _ q69 _ q43 _ q81 q42 _ q82 q120 q68 _ q80 q83))
                                     have q123 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q42) (Classical.byContradiction q122)
                                     have q124 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v z.G) q43 q74) (@Iff.refl _) q123
                                     let q128 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                     have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q128 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q130 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q129 q13
                                     have q131 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 (Ej 0) q42) (Tropic.X.NF.atom q7 (Ej 0)) (Tropic.X.NF.atom q7 q42) q130
                                     have q132 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ej 0) q42)) (Tropic.Op.leSub q7 (Ej 0) q42) (@And.left _ _ (Ej_trigger 7))
                                     have q133 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q129 q17 q18
                                     have q134 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q11 _ _ _ q131 q132) q133
                                     have q135 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q128 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) (Ej 0) (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q138 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q129 q137
                                     have q139 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q11 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q140 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q17 q139
                                     have q144 := fun (q127 : ¬Tropic.Promo q7 true q11 q42) => have q136 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q11 _ q42 _ (Tropic.X.NF.atom q7 q42) q127) q135 :);
                                       have q141 := (Tropic.X.D.plus _ _ _ _ _ _ q25 (Tropic.X.D.plus _ _ _ _ _ _ q136 q134 q138) q140 :); have q142 := (Tropic.X.D.doneNeg _ _ _ _ _ q141 (Tropic.X.NF.atom q7 q11) q22 :);
                                       (@Iff.mp (0 < q11) (¬Tropic.Good q7 true true q11) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q11) (@And.left _ _ (@Q_large _)) q142 :)
                                     have q149 := fun (q145 : Tropic.Promo q7 true q42 q74) => have q146 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q145) (Tropic.Step.cmp_z _ _ _ _ q77) :);
                                       have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 9 q74 11 rfl rfl) _ _ q81 q124 q146 _ (@Tropic.Mag.plus q7 _ q69 _ (@Tropic.Mag.strong q7 _ q69 _ q43 _ q81 q42 _ q82 q77 q68) _
                                       (@Tropic.Mag.weak q7 _ q69 q39 q42 _ q82 q74 _ (@Tropic.spot_intro q7 _ 9 q74 11 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q145) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q7 q69)))
                                       (@Tropic.checked q7 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q147) :)
                                     let q150 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q72 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))
                                     let q151 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q128) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q150)
                                     have q152 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q150 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q128)
                                     have q154 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q152 q153
                                     have q155 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q42 q72) (Tropic.X.NF.atom q7 q42) (Tropic.X.NF.atom q7 q72) q154
                                     have q156 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q135 q152 q18
                                     have q157 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q7 q42 true q74 q151 q155 q149) q156
                                     have q158 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q150 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q160 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q128)
                                     have q161 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q152 q160
                                     have q164 := fun (q126 : ¬Tropic.Promo q7 true q42 q72) => have q159 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q7 q42 _ q72 _ (Tropic.X.NF.atom q7 q72) q126) q158 :);
                                       have q162 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q159 q157 q161) (Tropic.X.NF.atom q7 q42) q129 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q144) q162 :)
                                     have q166 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Ej 0) q42)
                                     have q167 := Tropic.Mag.marked _ _ _ _ _ q75 (Tropic.Mag.rightMark _ _ _ _ q166)
                                     have q168 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Ej 0) q42)
                                     have q169 := Tropic.Mag.weak _ _ _ q39 _ _ q82 _ _ q75 (Tropic.Step.cost_lb q7 q42) (Tropic.Step.cmp_z _ _ _ _ q77) q168
                                     have q170 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q81)) _ (Tropic.Mag.plus _ _ _ _ q167 _ q169)
                                     have q171 := Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _ q82 q77 q68 _ q170 q83
                                     have q178 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q150)
                                     have q179 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q129 q178
                                     have q185 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q164)
                                     have q186 := Tropic.Step.cmp_link _ q39 _ _ q185 (Tropic.Step.cmp_z _ _ _ _ q77)
                                     have q190 := fun (q119 : Tropic.Cmp q7 q39 q4 q72) => have q176 := (fun (q165 : Tropic.Cmp q7 q39 q72 q42) => have q172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 _ _ q39 q4 _
                                       (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q72 _ (@Tropic.spot_intro q7 _ 0 q72 11 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q44) q168) _ (@Tropic.Mag.weak q7 _ _ q39 q72 _
                                       (@Tropic.spot_intro q7 _ 0 q72 11 rfl rfl) q42 _ q82 q165 (@Tropic.Step.cmp_link q7 q39 q42 q72 (@Tropic.Step.promo_cmp q7 q42 q72 _ (Classical.byContradiction q164))
                                       (Tropic.Step.cmp_z _ _ _ _ q77)) q168) :); have q173 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q81)) _ q167) _
                                       (Tropic.Mag.plus _ _ _ _ q169 _ q172) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ q81 _ _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q44 q68 _ q173 (@Tropic.checked q7 _ _ 11 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q171 q174) :) :); have q177 := (Tropic.X.D.small q7 true q72 true q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q128)
                                       (Tropic.X.NF.atom q7 q42) q176 :); have q183 := (fun (q125 : ¬Tropic.Promo q7 false q72 q74) => have q180 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q177 q135)
                                       (Tropic.X.D.lack _ _ _ _ _ q155 q125) q179 :); have q181 := (Tropic.X.D.doneNeg _ _ _ _ _ q180 (Tropic.X.NF.atom q7 q72) q152 :); (Tropic.Step.promo_sign _ _ _ _
                                       (Classical.byContradiction q164) q181 :) :); have q184 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q183) :); have q187 := (Tropic.Mag.plus _ _ _ _
                                       (@Tropic.Mag.strong q7 _ q69 q42 q43 _ q81 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q44 q68) _ (@Tropic.Mag.plus q7 _ q69 _ (@Tropic.Mag.weak q7 _ q69 q39 q4 _
                                       (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q72 _ (@Tropic.spot_intro q7 _ 0 q72 11 rfl rfl) q119 (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q69)) _ (@Tropic.Mag.weak q7 _ q69 q39 q72 _
                                       (@Tropic.spot_intro q7 _ 0 q72 11 rfl rfl) q74 _ (@Tropic.spot_intro q7 _ 9 q74 11 rfl rfl) q184 q186 (Tropic.Mag.twoMark q7 q69))) :); have q188 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                       (@Tropic.spot_intro q7 _ 9 q74 11 rfl rfl) _ _ q81 q124 (Tropic.Step.cmp_link _ q39 _ _ q184 q186) _ q187 (@Tropic.checked q7 _ _ 11 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q188) :)
                                     let q191 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q150
                                     have q192 := Tropic.X.D.small q7 true q4 true q72 q191 (Tropic.X.NF.atom q7 q72) q190
                                     have q193 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q7) q150
                                     have q194 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q193 rfl
                                     have q195 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                     have q196 := Tropic.Op.subRow q7 q73 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 7)))
                                     have q197 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q7) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q193 rfl
                                     have q198 := Tropic.X.NF.scale q7 q72 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 7))) q191 (@Cash.Proof.leaf (Hy ℝ)
                                       (Tropic.X.NF.setup q7) (⟨2, 0, 0⟩) q150) 0 2 1 0 rfl (@Tropic.Op.scaleMul q7 _ q72 _ 1 2 rfl (@Tropic.Op.castRow q7 2)) (Tropic.X.NF.atom q7 q72) q197
                                     have q199 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q150 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                     have q200 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q199 q115
                                     have q201 := Tropic.X.NF.sub _ _ _ _ _ _ _ q196 (Tropic.X.NF.atom q7 q73) q198 q200
                                     have q202 := @RTrop.le z.G (|Slip.pay (x c) j|) (2 * tier z 7)
                                     have q203 := Iff.mp q202 (@Fair.small _ qi1 _ _ _ q8 _ _ _ (g c) j)
                                     have q204 := @Iff.mp (Scale.R.val |Slip.pay (x c) j| ≤ Scale.R.val (2 * tier z 7)) (@Tropic.Good q7 true true (@Tropic.Op.sub q7 q73 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El
                                       (fixed ℝ)) _ (@Scale.R.val z.G 2) (Scale.R.val (tier z 7))))) (@Tropic.Op.leSub q7 q73 _) q203
                                     have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q114 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                     have q206 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q199 q205 q18
                                     have q207 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q201 q204) q206
                                     have q208 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) q114)
                                     have q209 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q199 q208
                                     have q210 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q192 q194) q207 q209
                                     have q211 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q9 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q212 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q205 q211
                                     have q213 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q214 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q213
                                     have q221 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q46 q49
                                     have q222 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q3 q2) (Tropic.X.NF.atom q7 q3) (Tropic.X.NF.atom q7 q2) q221
                                     have q223 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q54 q46 q18
                                     have q225 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q104 q213
                                     have q226 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
                                       (Tropic.X.NF.setup q7)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q227 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q225 q226
                                     have q232 := fun (q228 : Tropic.Promo q7 true q4 q65) => have q229 := (Tropic.Step.cmp_link _ q39 _ _ (Tropic.Step.promo_cmp _ _ _ _ q228) (Tropic.Step.cmp_z _ _ _ _ q44) :);
                                       have q230 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 10 q65 11 rfl rfl) _ _ q81 q88 q229 _ (@Tropic.Mag.plus q7 _ q69 _ (@Tropic.Mag.strong q7 _ q69 q42 q43 _ q81 q4 _
                                       (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q44 q68) _ (@Tropic.Mag.weak q7 _ q69 q39 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q65 _ (@Tropic.spot_intro q7 _ 10 q65 11 rfl rfl)
                                       (Tropic.Step.promo_cmp _ _ _ _ q228) (Tropic.Step.cmp_z _ _ _ _ q44) (Tropic.Mag.twoMark q7 q69))) (@Tropic.checked q7 _ _ 11 rfl rfl) :);
                                       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q230) :)
                                     have q233 := @Cash.Proof.both _ (Tropic.X.NF.setup q7) _ _ _ _ _ _ _ q94 q48 q18
                                     have q234 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q97 q232) q233
                                     have q236 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q7) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q7) q2 (nat_lit 1) (@Cash.Proof.eps
                                       (Hy ℝ) (Tropic.X.NF.setup q7))))
                                     have q237 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q236
                                     have q238 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q48 q213
                                     have q246 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q94 q115
                                     have q247 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q7 q73 q9) (Tropic.X.NF.atom q7 q73) (Tropic.X.NF.atom q7 q9) q246
                                     have q248 := Tropic.X.D.good _ true q9 false _ _ q247 (Tropic.Op.maxX q7 q9 q111)
                                     have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q7) q114 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                     have q250 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q7) _ _ _ _ _ q249 q105
                                     have q258 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                            fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) 3 q73 11 rfl rfl
                                     have q259 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q72) fun h => q4) (Tropic.fork q7 2 (fun h => q9) (Tropic.fork q7 3 (fun h => q73)
                                                                            fun h => q43))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q42) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q42) fun h => Tropic.Step.cost q7 q4))
                                       (Tropic.fork q7 8 (fun h => Ej 50) (Tropic.fork q7 9 (fun h => q74) fun h => q65))) }) 0 q72 11 rfl rfl
                                     have q272 := fun (q1 : ¬q3 ≤ q4) => have q59 := (fun (q57 : ¬Tropic.Good q7 true false (Tropic.Op.sub q7 q3 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q3 q4) (@Tropic.Step.sign_cover q7 _ q57)) :);
                                       have q63 := (Tropic.X.D.good _ _ q4 _ _ _ q62 (Classical.byContradiction q59) :); have q103 := (Tropic.X.D.plus _ _ _ _ _ _ q63 (Tropic.X.D.lack q7 q4 false q65 q93 q97 q92) q102 :); have q218 := (fun
                                       (q45 : ¬Tropic.Good q7 false false q40) => have q52 := (Tropic.Op.maxComp q7 q2 (Tropic.Op.neg q7 q2) q45 :); have q53 := (Tropic.Step.of_zero _ (Tropic.Op.sub q7 q3 (Tropic.Op.neg q7 q2)) true q52 :);
                                       have q56 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q4 _ _ _ q51 q53) q55 :); have q215 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q56 q103 q110)
                                       (Tropic.X.D.plus _ _ _ _ _ _ q118 q210 q212) q214 :); have q216 := (Tropic.X.D.doneNeg _ _ _ _ _ q215 (Tropic.X.NF.atom q7 q4) q12 :); (Tropic.Step.promo_sign _ _ _ _
                                       (Classical.byContradiction q37) q216 :) :); have q220 := (fun (q38 : Tropic.Cmp q7 q39 q4 q40) => Tropic.Step.cmp_link _ _ _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q44) (Classical.byContradiction q218) :);
                                       have q224 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q222 q220) q223 :); have q242 := (fun (q5 : ¬Tropic.Promo q7 true q4 q9) => have q235 := (Tropic.X.D.negate _ _ _ _ _
                                       (@Tropic.X.D.lack q7 q4 _ q9 _ (Tropic.X.NF.atom q7 q9) q5) q113 :); have q239 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q224 q63 q227)
                                       (Tropic.X.D.plus _ _ _ _ _ _ q235 q234 q237) q238 :); have q240 := (Tropic.X.D.doneNeg _ _ _ _ _ q239 (Tropic.X.NF.atom q7 q4) q12 :); (Tropic.Step.promo_sign _ _ _ _
                                       (Classical.byContradiction q37) q240 :) :); have q254 := (fun (q244 : ¬Tropic.Cmp q7 q39 q9 q73) => have q245 := (Tropic.X.D.small q7 true q9 true q73 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7)
                                       (⟨1, 0, 0⟩) q114) (Tropic.X.NF.atom q7 q73) q244 :); have q251 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q245 q205) q248 q250 :); have q252 := (Tropic.X.D.doneNeg _ _ _ _ _ q251
                                       (Tropic.X.NF.atom q7 q9) q94 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q242) q252 :) :); have q255 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q242) :);
                                       have q256 := (Tropic.Step.cmp_link _ q39 _ _ q255 (Tropic.Step.cmp_z _ _ _ _ q44) :); have q257 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q254) q256 :); have q264 := (fun
                                       (q243 : Tropic.Cmp q7 q39 q73 q72) => have q260 := (Tropic.Mag.weak _ _ _ _ _ _ q258 _ _ q259 q243 q257 (Tropic.Mag.rootMark q7 q39) :); have q261 := (Tropic.Mag.plus _ _ _ _ q260 _
                                       (@Tropic.Mag.weak q7 _ q39 q39 q9 _ (@Tropic.spot_intro q7 _ 2 q9 11 rfl rfl) q73 _ q258 (Classical.byContradiction q254) q256 (Tropic.Mag.rootMark q7 q39)) :); have q262 := (Tropic.Mag.plus _ _ _ _
                                       (@Tropic.Mag.weak q7 _ q39 q39 q4 _ (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 2 q9 11 rfl rfl) (@Tropic.Step.promo_cmp q7 q4 q9 _ (Classical.byContradiction q242))
                                       (Tropic.Step.cmp_z _ _ _ _ q44) (@Tropic.Mag.rootMark q7 q39)) _ q261 :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q72 11 rfl rfl) _ _
                                       (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) q190 q186 _ q262 (@Tropic.checked q7 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :); have q265 := (Tropic.X.D.small q7 true q73 true q72 q191
                                       (Tropic.X.NF.atom q7 q72) q264 :); have q266 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q265 q194) (@Tropic.X.D.negate q7 _ q73 _ _
                                       (@Tropic.X.D.good q7 _ q73 _ _ _ q201 q204) q206) q209 :); have q267 := (Tropic.X.D.doneNeg _ _ _ _ _ q266 (Tropic.X.NF.atom q7 q73) q249 :); have q268 := (Tropic.X.D.good q7 true q9 true q73
                                       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q7) (⟨1, 0, 0⟩) q114) (Tropic.X.NF.atom q7 q73) q267 :); have q269 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q268 q205) q248 q250 :);
                                       have q270 := (Tropic.X.D.doneNeg _ _ _ _ _ q269 (Tropic.X.NF.atom q7 q9) q94 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q242) q270 :)
                                     exact Classical.byContradiction q272)
  have v c : hsum (fun i => u c (d c i)) ≤ -(hcard p.tests * Ej 8) := by
    have e : hsum (fun i => u c (d c i)) =ₐ[z.G.v] (sales (d c) (x c)).val :=
      Scale.sum_approx (by exact fun I => plot_fun fun J r x a => Plot.app (legal_ieval_const (ieval u c) J) (Plot.app (legal_ieval_const (ieval d c) J) ‹Plot x›)) (fun i => a c (d c i))
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := instHFiniteHFin (EjN 19)
     let q3 := hsum fun i => ieval (ieval u c) (ieval (ieval d c) i)
     let q4 : (Hy ℝ) := hnatCast (hcard p.tests)
     let q5 := Ej 8
     let q6 := q4 * q5
     let q7 := -q6
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Q 509999999
     let q11 := Slack 550000000
     let q12 := Tropic.Step.one q9
     have q13 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     let q15 := Tropic.Step.zero q9
     have q17 := fun (q14 : Tropic.Good q9 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q9 true true q11) (Tropic.Op.ltNot q9 q15 q11) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q9 q11 true q14)
     have q18 := Tropic.Step.cmp_link q9 (Scale.v menuScale) q11 q12 (@And.right _ _ (@SlackS_cmp _)) q17
     let q19 := Ej 11
     let q20 := Slack 0
     let q21 := Scale.R.val (Scale.res z.G q19)
     let q22 := q19 - q21
     let q23 := Q 510000000
     let q24 := Tropic.Step.cost q9 q23
     let q25 := Tropic.Step.cost q9 (Scale.v menuScale)
     have q26 := @instSmallGPad _ qi1
     let q27 := Scale.R.val (sales (ieval d c) (x c))
     let q28 := q3 - q27
     let q29 := tier z 11
     have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q31 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (-q29)) (@Scale.R.val z.G 2)
     let q32 := Tropic.Op.sub q9 q27 q31
     have q33 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 2 (Tropic.Step.cost q9 q11) 15 rfl rfl
     let q34 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q5) q19) q11) (Scale.v z.G)
     have q35 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q34)
     have q36 := Tropic.Mag.marked _ _ _ _ _ q33 (Tropic.Mag.rightMark _ _ _ _ q35)
     have q37 := Tropic.Mag.plus _ _ _ _ q36 _ (@Tropic.Mag.weak q9 _ q34 _ q11 _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) _ _ q33 (@Tropic.Step.cost_lb q9 q11) q17 (@Tropic.Mag.twoMark q9 q34))
     have q38 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q12 15 rfl rfl))) _ q37
     have q39 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q13 q18 _ q38 (@Tropic.checked q9 _ _ 15 rfl rfl)
     have q40 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 11 rfl)
     have q41 := @Iff.mp _ (¬Tropic.Cmp q9 q5 q19 q12) (@Iff.refl _) q40
     let q42 := Tropic.Step.two q9
     have q43 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 3 q19 15 rfl rfl
     have q44 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 4 (Tropic.Step.cost q9 q19) 15 rfl rfl
     have q45 := Tropic.Mag.weak _ _ _ q42 _ _ q43 _ _ q44 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q9 q34)
     have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q34 q19 _ (@Tropic.spot_intro q9 _ 4 _ 15 rfl rfl) (@Tropic.Mag.rightMark q9 q34 _ q19 (@Tropic.Mag.leftMark q9 q34 _ q11 q35))) _ q45
     have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q34 _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q12 15 rfl rfl))) _ q46
     have q48 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 0 q12 15 rfl rfl
     have q49 := Tropic.checked q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3 (fun h =>
                                        q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8 (fun h => q5)
                                        (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
     have q50 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q43 q41 q18 _ q47 q49
     have q51 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 11) 50 rfl)
     have q52 := @Iff.mp _ (¬Tropic.Cmp q9 q19 (Ej 50) q12) (@Iff.refl _) q51
     have q53 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 5 _ 15 rfl rfl) _ _ q48 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q52) (@Tropic.Mag.rightMark q9 q34 _ _ (Tropic.Mag.rootMark q9 q34))
     have q54 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 5 (Ej 50) 15 rfl rfl
     have q55 := Tropic.checked q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3 (fun h =>
                                        q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8 (fun h => q5)
                                        (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
     have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q54 q52 q18 _ q53 q55
     have q57 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q50) q56
     have q58 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q34 _ q19 (@Tropic.Mag.leftMark q9 q34 _ q11 q35))
     have q59 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                           (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                           (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) 7 (Tropic.Step.cost q9 q5) 15 rfl rfl
     have q60 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q34 _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ (Tropic.Mag.marked _ _ _ _ _ q59 q58)
     have q61 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
     have q62 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) q5 q12) (@Iff.refl _) q61
     have q63 := Tropic.Mag.weak _ _ _ q42 _ _ (@Tropic.spot_intro q9 _ 8 q5 15 rfl rfl) _ _ q59 (Tropic.Step.cost_lb q9 q5) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q9 q34)
     have q65 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q66 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q67 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q65 q66
     have q68 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Ej 0) q5) (Tropic.X.NF.atom q9 (Ej 0)) (Tropic.X.NF.atom q9 q5) q67
     have q69 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) q5)) (Tropic.Op.leSub q9 (Ej 0) q5) (@And.left _ _ (@Ej_trigger _))
     have q70 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q71 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     have q72 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q65 q70 q71
     have q73 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q20 _ _ _ q68 q69) q72
     have q74 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q76 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q77 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q65 q76
     have q78 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Ej 0) q23)) (Tropic.Op.eqSub q9 (Ej 0) q23) (And.left (And.right (Ej_trigger 11)))
     have q79 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q80 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q81 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q79 q80
     have q82 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Ej 0) q23) (Tropic.X.NF.atom q9 (Ej 0)) (Tropic.X.NF.atom q9 q23) q81
     have q83 := Tropic.X.D.good _ _ q20 _ _ _ q82 (Tropic.Step.of_zero _ _ false q78)
     have q84 := And.right (And.right (And.right (Slack_growth 0)))
     have q85 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q20 q23)) (Tropic.Op.eqSub q9 q20 q23) q84
     have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q79 q86
     have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q20 q23) (Tropic.X.NF.atom q9 q20) (Tropic.X.NF.atom q9 q23) q87
     have q89 := Tropic.X.D.good _ _ q20 _ _ _ q88 (Tropic.Step.of_zero _ _ true q85)
     have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q91 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q79 q90 q71
     have q92 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q93 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q79 q92
     have q94 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q95 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q93 q94
     have q96 := Tropic.X.D.plus _ _ _ _ _ _ q83 (Tropic.X.D.negate _ _ _ _ _ q89 q91) q95
     have q97 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q98 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q97 q92
     have q100 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q103 := fun (q64 : ¬Tropic.Promo q9 true q20 q5) => have q75 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q20 _ q5 _ (Tropic.X.NF.atom q9 q5) q64) q74 :); have q99 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q75 q73 q77) q96 q98 :); have q101 := (Tropic.X.D.doneNeg _ _ _ _ _ q99 (Tropic.X.NF.atom q9 q20) q100 :);
       (@Iff.mp (0 < q20) (¬Tropic.Good q9 true true q20) (Tropic.Op.ltNot q9 q15 q20) (@And.left _ _ (@Slack_growth _)) q101 :)
     have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
     have q105 := @Nat.le_of_ble_eq_true (Nat.succ 0) 550000000 rfl
     have q106 := @Iff.mp _ (¬Tropic.Cmp q9 q11 q20 q12) (@Iff.refl _) (Slack_gap q105)
     have q107 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 6 q20 15 rfl rfl
     have q108 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 8 q5 15 rfl rfl
     have q109 := Tropic.Mag.weak _ _ _ q42 _ _ q107 _ _ q108 q104 (Tropic.Step.cmp_z _ _ _ _ q106) (Tropic.Mag.twoMark q9 q34)
     have q110 := Tropic.Mag.plus _ _ _ _ q60 _ (Tropic.Mag.plus _ _ _ _ q63 _ q109)
     have q111 := Tropic.checked q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3 (fun h =>
                                         q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8 (fun h => q5)
                                         (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) 15 rfl rfl
     have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q107 q106 q18 _ q110 q111
     have q114 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Ej 0) q5) q19) (Scale.v z.G))
     have q115 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q114)
     have q116 := Tropic.Mag.marked _ _ _ _ _ q59 (Tropic.Mag.rightMark _ _ _ _ q115)
     have q117 := Tropic.Mag.plus _ _ _ _ q116 _ (@Tropic.Mag.weak q9 _ _ q42 q5 _ q108 _ _ q59 (Tropic.Step.cost_lb q9 q5) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q9 _))
     have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ q117
     have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q108 q62 q18 _ q118 (@Tropic.checked q9 _ _ 15 rfl rfl)
     have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ (@Tropic.Mag.plus q9 _ _ _ (@Tropic.Mag.marked q9 _ _ q19 _ q44 (@Tropic.Mag.rightMark q9 _ _ q19
       (Tropic.Mag.leftMark _ _ _ _ q114))) _ (@Tropic.Mag.weak q9 _ _ q42 q19 _ q43 _ _ q44 (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.twoMark q9 _)))
     have q121 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q43 q41 q18 _ q120 q49
     have q122 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q119 q121) (@Tropic.Mag.forceOut q9 _ _ q19 q12 _ q48 _ _ q54 q52 q18 _ (@Tropic.Mag.weak q9 _ _ _ _ _ q54 q12 _ q48 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q52)
       (@Tropic.Mag.rightMark q9 _ _ _ q114)) q55)
     have q124 := fun (q113 : ¬Tropic.Cmp q9 (Scale.v z.G) q19 q12) => have q123 := (Tropic.Mag.joinOut _ _ _ _ q122 (@Tropic.Mag.forceOut q9 _ _ _ q12 _ q48 q19 _ q43 q113 q18 _ q120 q49) :); (Tropic.Mag.finish _ _ q123 :)
     have q125 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q19) (Classical.byContradiction q124)
     have q126 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q12 q22) (@Iff.refl _) q125
     let q131 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9))))
     have q132 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q133 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q4 _ _ _ 1 q132
     have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q133 rfl
     have q135 := Tropic.X.NF.mul q9 q4 q5 q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q131 (@Eq.refl (Hy ℝ) q6) (Tropic.X.NF.atom q9 q4)
       (Tropic.X.NF.atom q9 q5) q134
     have q137 := Tropic.Mag.marked _ _ _ _ _ q33 (@Tropic.Mag.rightMark q9 _ q10 q11 (@Tropic.Mag.leftMark q9 _ _ q5 (@Tropic.Mag.rootMark q9 _)))
     have q138 := Tropic.Mag.plus _ _ _ _ q137 _ (@Tropic.Mag.weak q9 _ _ q42 q11 _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) _ _ q33 (@Tropic.Step.cost_lb q9 q11) q17 (@Tropic.Mag.twoMark q9 _))
     have q139 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ q138
     have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) q13 q18 _ q139 (@Tropic.checked q9 _ _ 15 rfl rfl)
     let q141 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q11) q5
     have q142 := Tropic.Mag.ofUnit _ _ q141 _ (@Tropic.Mag.ofOne q9 _ _ q48)
     have q143 := Tropic.Mag.marked _ _ _ _ _ q59 (@Tropic.Mag.rightMark q9 q141 _ q5 (@Tropic.Mag.rootMark q9 q141))
     have q144 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q142 _ q143) _ (@Tropic.Mag.plus q9 _ q141 _ (@Tropic.Mag.weak q9 _ q141 q42 q5 _ q108 _ _ q59 (Tropic.Step.cost_lb q9 q5) (Tropic.Step.cmp_z _ _ _ _ q62)
       (@Tropic.Mag.twoMark q9 q141)) _ (@Tropic.Mag.weak q9 _ q141 q42 q20 _ q107 q5 _ q108 q104 (Tropic.Step.cmp_z _ _ _ _ q106) (@Tropic.Mag.twoMark q9 q141)))
     have q145 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q107 q106 q18 _ q144 q111
     have q146 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
     have q147 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q23 q12) (@Iff.refl _) (Q_gap q146)
     have q156 := fun (q154 : Tropic.Good q9 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q9 true true q10) (Tropic.Op.ltNot q9 q15 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q9 q10 true q154)
     have q157 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 17 q10 15 rfl rfl
     have q158 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 18 (Tropic.Step.cost q9 q10) 15 rfl rfl
     have q159 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 q42 q10)
     have q160 := Tropic.Mag.weak _ _ _ q42 _ _ q157 _ _ q158 (Tropic.Step.cost_lb q9 q10) q156 (Tropic.Mag.leftMark _ _ _ _ q159)
     have q161 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ _ q10 _ (@Tropic.spot_intro q9 _ 18 _ 15 rfl rfl) (@Tropic.Mag.rightMark q9 _ q42 q10 (@Tropic.Mag.rootMark q9 _))) _ q160
     have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ q161
     have q163 := @Iff.mp _ (¬Tropic.Cmp q9 q42 q10 q12) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q164 := Tropic.checked q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3 (fun h =>
                                         q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8 (fun h => q5)
                                         (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h => Scale.v menuScale)
       (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28) (Tropic.fork q9 20 (fun h =>
       q21) fun h => q32)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))))) 15 rfl rfl
     have q165 := Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q157 q163 q18 _ q162 q164
     have q168 := fun (q166 : Tropic.Good q9 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q166)
     have q175 := fun (q153 : Tropic.Cmp q9 q42 q25 q12) => have q169 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 12 q25 15 rfl rfl) _ _ q48 q153 q168 (Tropic.Mag.leftMark _ _ _ _ q159) :); have q170 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q48))) _ q169 :); have q171 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 12 q25 15 rfl rfl) _ q170
       (@Tropic.checked q9 _ _ 15 rfl rfl) :); have q172 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) _ _ q48 (@And.right _ _ (@SlackS_cmp _)) q17 q171 :); have q173 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _
       (@Tropic.spot_intro q9 _ 1 q11 15 rfl rfl) q13 q18 _ q172 (@Tropic.checked q9 _ _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q173) :)
     have q176 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 12 q25 15 rfl rfl
     have q177 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 13 (Scale.v menuScale) 15 rfl rfl
     have q178 := Tropic.Mag.weak _ _ _ q42 _ _ q176 _ _ q177 (Tropic.Step.cost_ub _ _ q175) q168 (Tropic.Mag.twoMark q9 q141)
     have q179 := Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.cost_ub _ _ q175) q168
     have q180 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q141 _ q5 (@Tropic.Mag.rootMark q9 q141))
     have q181 := Tropic.Mag.weak _ _ _ _ _ _ q177 _ _ q48 (@And.left _ _ (@SlackS_cmp _)) q179 q180
     have q182 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q141 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q48))) _ (Tropic.Mag.plus _ _ _ _ q178 _ q181)
     have q183 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 12 q25 15 rfl rfl) _ q182 (@Tropic.checked q9 _ _ 15 rfl rfl)
     have q191 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q4 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q196 := Tropic.X.NF.sub _ q15 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ _ (Tropic.Op.negRow q9 q6) (@Eq.refl (Hy ℝ) q15) q135 q195
     have q197 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q198 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q191 q197
     have q199 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q3 q7) (Tropic.X.NF.atom q9 q3) q196 q198
     have q201 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q202 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q201 q197
     have q203 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q3 q27) (Tropic.X.NF.atom q9 q3) (Tropic.X.NF.atom q9 q27) q202
     have q205 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q206 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q201 q205 q71
     have q207 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q131 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q208 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q131 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
     have q209 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q207 q205 q208
     have q211 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q212 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q195 q211
     have q222 := Tropic.Op.flipMul q9 (-Scale.R.val q29) (Tropic.Op.inv q9 2) q31 (Tropic.Op.divRow q9 (-Scale.R.val q29) 2)
     have q223 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
     let q224 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q225 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q224
     have q226 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q224 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q227 := Tropic.X.NF.sub _ q15 _ (-Scale.R.val q29) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ _ (Tropic.Op.negRow q9 q21) rfl (Tropic.X.NF.atom q9 q21) q226
     have q228 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q224
     have q229 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (⟨0, 1, 1⟩) q228 rfl
     have q230 := Tropic.X.NF.scale q9 (-Scale.R.val q29) q31 q225 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 1⟩) q224) 1 1 0 1 (@Eq.refl Bool true) (Tropic.Op.scaleMul _ _ _ _ _ _ q222 q223) q227 q229
     have q231 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q224 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
     have q232 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q233 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q231 q232
     have q234 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q27 q31) (Tropic.X.NF.atom q9 q27) q230 q233
     have q235 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q228 rfl
     have q236 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q237 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q236 (@Eq.refl Bool true)
     have q238 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224)
     have q239 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q237 q235 q238
     have q245 := fun (q241 : Tropic.Cmp q9 q42 q19 q22) => have q242 := (Tropic.Step.cmp_link _ _ _ _ q241 (Tropic.Step.cmp_z _ _ _ _ q41) :); have q243 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) _ _ q48 q126 q242 _ (@Tropic.Mag.plus q9 _ q34 _ (@Tropic.Mag.strong q9 _ q34 q5 q12 _ q48 q19 _ q43 q41 q18) _ (@Tropic.Mag.weak q9 _ q34 q42 q19 _ q43 q22 _
       (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) q241 (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q9 q34))) (@Tropic.checked q9 _ _ 15 rfl (@Eq.refl Bool true)) :); have q244 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q57 q112) q243 :); (Tropic.Mag.finish _ _ q244 :)
     let q246 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
       (Tropic.X.NF.setup q9)))) q225
     have q247 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q248 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q226 q247
     have q249 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q19 q21) (Tropic.X.NF.atom q9 q19) (Tropic.X.NF.atom q9 q21) q248
     have q250 := Tropic.X.D.small q9 false q19 false q22 q246 q249 q245
     have q251 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q224 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q252 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q253 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
     have q254 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q252 q251 q253
     have q256 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q236 rfl
     have q257 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q258 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q257 q247
     have q268 := fun (q266 : ¬Tropic.Good q9 true false q23) => @Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23) (Tropic.Op.ltNot q9 q15 q23) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q266)
     have q269 := Tropic.X.D.good q9 true q21 false q23 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (Tropic.X.NF.atom q9 q23) (Classical.byContradiction q268)
     have q270 := Tropic.X.D.good _ _ q21 _ _ _ q82 (Tropic.Step.of_zero _ _ false q78)
     have q271 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q272 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q271 q80
     have q273 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q274 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q273 q66
     have q275 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 (Ej 0) q19) (Tropic.X.NF.atom q9 (Ej 0)) (Tropic.X.NF.atom q9 q19) q274
     have q276 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) q19)) (Tropic.Op.leSub q9 (Ej 0) q19) (@And.left _ _ (Ej_trigger 11))
     have q277 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q273 q70 q71
     have q278 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q21 _ _ _ q275 q276) q277
     have q279 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q280 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q279 q226 q71
     have q282 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q273 q76
     have q283 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224)
     have q284 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q282 q283
     have q285 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224)
     have q286 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q70 q285
     have q296 := fun (q264 : ¬Tropic.Good q9 true false q21) => have q289 := (fun (q265 : ¬Tropic.Promo q9 true q21 q22) => have q281 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q249 q265) q280 :);
       have q287 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q269 q270 q272) (Tropic.X.D.plus _ _ _ _ _ _ q281 q278 q284) q286 :); have q288 := (Tropic.X.D.donePos _ _ _ _ q287 (Tropic.X.NF.atom q9 q21) :);
       (q264 q288 :) :); have q290 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q289) :); have q292 := (fun (q291 : Tropic.Good q9 false false q21) => q264 (Tropic.Step.of_zero q9 q21 false q291) :);
       have q293 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q34 _ q12 _ q48 q21 _ (@Tropic.spot_intro q9 _ 20 q21 15 rfl rfl) (@Tropic.X.G.lower q9 _ q21 (@XRTrop.val _ _) (@Eq.refl Bool true) q292) q18
       (@Tropic.Mag.rightMark q9 q34 _ _ (Tropic.Mag.rootMark q9 q34))) _ (@Tropic.Mag.weak q9 _ q34 q42 q21 _ (@Tropic.spot_intro q9 _ 20 q21 15 rfl rfl) q22 _ (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) q290 q292
       (Tropic.Mag.twoMark q9 q34)) :); have q294 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) _ _ q48 q126 (Tropic.Step.cmp_link _ q42 _ _ q290 q292) _ q293 (@Tropic.checked q9 _ _ 15 rfl
       (@Eq.refl Bool true)) :); have q295 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q112) q294 :); (Tropic.Mag.finish _ _ q295 :)
     have q297 := Tropic.X.D.good _ _ q32 _ _ (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224) (Tropic.X.NF.atom q9 q21) (Classical.byContradiction q296)
     have q298 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) q228 rfl
     have q300 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 1⟩) q224)
     have q302 := @RTrop.le z.G (sales (ieval d c) (x c)) (-q29 / 2)
     have q303 := Iff.mp q302 (@Fair.cash _ qi1 _ _ _ q26 _ _ _ (g c))
     have q304 := Tropic.Op.leSub q9 q27 q31
     have q305 := (Iff.mp q304 (by exact_mod_cast q303) : (Tropic.Good q9 true true q32))
     have q310 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 21 q32 15 rfl rfl
     have q311 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 16 q27 15 rfl rfl
     have q316 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) q228 rfl
     have q317 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 2, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q225
     have q318 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q256 q316 q317
     have q319 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q23 _ _ _ q234 q305) q318
     have q320 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q225
     have q321 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
     have q322 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q321 q320
     have q324 := Tropic.X.D.good _ _ q23 _ _ _ q82 (Tropic.Step.of_zero _ _ false q78)
     have q326 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224)
     have q327 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q224))
     have q328 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q70 q326 q327
     have q329 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q330 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q226 q329
     have q337 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q34 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q48))) _ (@Tropic.Mag.scaleLB q9 _ q34 q23 _ (@Tropic.spot_intro q9 _ 10 q24 15 rfl rfl))
     have q341 := fun (q339 : Tropic.Good q9 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q339)
     have q345 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 10 q24 15 rfl rfl
     have q350 := fun (q338 : Tropic.Cmp q9 q42 q24 q12) => have q342 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 10 q24 15 rfl rfl) _ _ q48 q338 q341 (Tropic.Mag.leftMark _ _ _ _ q159) :); have q343 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q48))) _ q342 :); have q344 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 10 q24 15 rfl rfl) _ q343 (@Tropic.checked q9 _ _ 15 rfl
       (@Eq.refl Bool true)) :); have q346 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q345 q344) _ (@Tropic.Mag.weak q9 _ _ q42 q23 _ (@Tropic.spot_intro q9 _ 11 q23 15 rfl rfl) q24 _ q345 (@Tropic.Step.cost_lb q9 q23)
       (Tropic.Step.cmp_z _ _ _ _ q147) (Tropic.Mag.leftMark _ _ _ _ q159)) :); have q347 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q48)) _ q346 :);
       have q348 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ (@Tropic.spot_intro q9 _ 11 q23 15 rfl rfl) q147 q18 _ q347 (@Tropic.checked q9 _ _ 15 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q348) :)
     have q351 := Tropic.spot_intro q9 ({ base := 15, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q12) fun h => q11) (Tropic.fork q9 2 (fun h => Tropic.Step.cost q9 q11) (Tropic.fork q9 3
                                            (fun h => q19) fun h => Tropic.Step.cost q9 q19))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => Ej 50) (Tropic.fork q9 6 (fun h => q20) fun h => Tropic.Step.cost q9 q5)) (Tropic.fork q9 8
                                            (fun h => q5) (Tropic.fork q9 9 (fun h => q22) fun h => q24)))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q23) fun h => q25) (Tropic.fork q9 13 (fun h =>
       Scale.v menuScale) (Tropic.fork q9 14 (fun h => q4) fun h => q6))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => q27) (Tropic.fork q9 17 (fun h => q10) fun h => Tropic.Step.cost q9 q10)) (Tropic.fork q9 19 (fun h => q28)
       (Tropic.fork q9 20 (fun h => q21) fun h => q32)))) }) 11 q23 15 rfl rfl
     have q352 := Tropic.Mag.weak _ _ _ q42 _ _ q345 _ _ q351 (Tropic.Step.cost_ub _ _ q350) q341 (Tropic.Mag.twoMark q9 q34)
     have q356 := fun (q1 : ¬q3 ≤ q7) => have q194 := (fun (q192 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q3 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q3 q7) (@Tropic.Step.sign_cover q9 _ q192)) :);
       have q200 := (Tropic.X.D.good _ _ q27 _ _ _ q199 (Classical.byContradiction q194) :); have q314 := (fun (q128 : Tropic.Promo q9 false q23 q27) => have q148 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q128)
       (Tropic.Step.cmp_z _ _ _ _ q147) :); have q220 := (fun (q129 : Tropic.Cmp q9 q42 q19 q27) => have q189 := (fun (q136 : Tropic.Cmp q9 q42 q27 q6) => have q149 := (Tropic.Mag.ofMul _ _ _ _
       (@Tropic.spot_intro q9 _ 14 q4 15 rfl rfl) _ _ q108 _ _ (@Tropic.spot_intro q9 _ 15 q6 15 (@Eq.refl (Hy ℝ) q6) rfl) rfl (Tropic.Step.cmp_link _ _ _ _ q136 q148) :); have q152 := (fun (q150 : Tropic.Good q9 false false q4) =>
       Tropic.Step.cmp_link _ _ _ _ q136 q148 (Tropic.Step.prod_left q9 q4 q5 q6 rfl q150) :); have q184 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 14 q4 15 rfl rfl) _ _ q48 (@count_size _ qi1 m p) q152 q183 :);
       have q185 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q141 _ q149) _ (Tropic.Mag.plus _ _ _ _ q184 _ q143) :); have q186 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q141 q42 q5 _ q108 _ _ q59 (Tropic.Step.cost_lb q9 q5)
       (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q9 q141)) _ (@Tropic.Mag.plus q9 _ q141 _ (@Tropic.Mag.weak q9 _ q141 q42 q19 _ q43 q27 _ (@Tropic.spot_intro q9 _ 16 q27 15 rfl rfl) q129 (Tropic.Step.cmp_z _ _ _ _ q41)
       (Tropic.Mag.twoMark q9 q141)) _ (@Tropic.Mag.weak q9 _ q141 q42 q27 _ (@Tropic.spot_intro q9 _ 16 q27 15 rfl rfl) q6 _ (@Tropic.spot_intro q9 _ 15 q6 15 (@Eq.refl (Hy ℝ) q6) rfl) q136 q148 (Tropic.Mag.twoMark q9 q141))) :);
       have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ q48 _ _ q43 q41 q18 _ (Tropic.Mag.plus _ _ _ _ q185 _ q186) (@Tropic.checked q9 _ _ 15 rfl rfl) :); have q188 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q140 q145) q187 :); (Tropic.Mag.finish _ _ q188 :) :); have q190 := (Tropic.X.D.small q9 true q27 true q6 q131 q135 q189 :); have q215 := (fun (q130 : ¬Tropic.Promo q9 true q27 q28) =>
       have q204 := (Tropic.X.D.lack q9 q27 true q28 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q3 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) q203 q130 :);
       have q210 := (Tropic.X.D.plus _ _ _ _ _ _ q200 (Tropic.X.D.negate _ _ _ _ _ q204 q206) q209 :); have q213 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q190 q191) q210 q212 :);
       have q214 := (Tropic.X.D.donePos _ _ _ _ q213 (Tropic.X.NF.atom q9 q27) :); (Tropic.Step.promo_sign _ _ _ _ q128 q214 :) :); have q216 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q215) :);
       have q217 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q9 _ q34 q5 q12 _ q48 q19 _ q43 q41 q18) _ (@Tropic.Mag.plus q9 _ q34 _ (@Tropic.Mag.weak q9 _ q34 q42 q19 _ q43 q27 _ (@Tropic.spot_intro q9 _ 16 q27 15 rfl rfl) q129
       (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q9 q34)) _ (@Tropic.Mag.weak q9 _ q34 q42 q27 _ (@Tropic.spot_intro q9 _ 16 q27 15 rfl rfl) q28 _ (@Tropic.spot_intro q9 _ 19 q28 15 rfl rfl) q216 q148
       (Tropic.Mag.twoMark q9 q34))) :); have q218 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 19 q28 15 rfl rfl) _ _ q48 (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ q42 _ _ q216 q148) _ q217
       (@Tropic.checked q9 _ _ 15 rfl rfl) :); have q219 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q112) q218 :); (Tropic.Mag.finish _ _ q219 :) :); have q255 := (Tropic.X.D.small q9 false q19 true q27 (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q27) q220 :); have q261 := (fun
       (q221 : ¬Tropic.Cmp q9 q42 q19 q32) => have q240 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q234 q221) q239 :); have q259 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q255 q256)
       (Tropic.X.D.plus _ _ _ _ _ _ q240 q250 q254) q258 :); have q260 := (Tropic.X.D.donePos _ _ _ _ q259 (Tropic.X.NF.atom q9 q19) :); (Tropic.Step.cmp_z _ _ _ _ q41 q260 :) :); have q262 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _
       (@Tropic.spot_intro q9 _ 21 q32 15 rfl rfl) (Classical.byContradiction q261) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.rootMark q9 q42) :); have q308 := (fun (q263 : ¬Tropic.Cmp q9 q42 q32 q27) =>
       have q299 := (Tropic.X.D.small q9 true q32 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (Tropic.X.NF.atom q9 q27) q263 :); have q301 := (Tropic.X.D.plus _ _ _ _ _ _ q299 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q297 q298) q300 :); have q306 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q301 q234) q305 :);
       (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) (Tropic.Step.cmp_z _ _ _ _ q41) q306 :) :); have q309 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q261) (Tropic.Step.cmp_z _ _ _ _ q41) :);
       have q312 := (Tropic.Mag.weak _ _ _ _ _ _ q310 _ _ q311 (Classical.byContradiction q308) q309 (Tropic.Mag.rootMark q9 q42) :); have q313 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 16 q27 15 rfl rfl) _ _ q43 q220 q148 _ (Tropic.Mag.plus _ _ _ _ q262 _ q312) (@Tropic.checked q9 _ _ 15 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q313 :) :);
       have q315 := (Tropic.X.D.lack q9 q23 false q27 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (Tropic.X.NF.atom q9 q27) q314 :); have q323 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q315 q237) q319 q322 :); have q334 := (fun (q127 : ¬Tropic.Promo q9 true q23 q22) =>
       have q325 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q9 _ q23 q246 _ (@Tropic.X.D.lack q9 q23 _ q22 q246 q249 q127) q280) (@Tropic.X.D.negate q9 _ q23 _ _ (@Tropic.X.D.good q9 _ q23 _ _ _ q275 q276) q277) q284 :);
       have q331 := (Tropic.X.D.plus _ _ _ _ _ _ q323 (Tropic.X.D.plus _ _ _ _ _ _ q324 q325 q328) q330 :); have q332 := (Tropic.X.D.doneNeg _ _ _ _ _ q331 (Tropic.X.NF.atom q9 q23) q79 :); (@Iff.mp (0 < q23) (¬Tropic.Good q9 true true q23)
       (Tropic.Op.ltNot q9 q15 q23) (@And.left _ _ (@Q_large _)) q332 :) :); have q335 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q334) :); have q336 := (Tropic.Step.cmp_link _ q42 _ _ q335
       (Tropic.Step.cmp_z _ _ _ _ q147) :); have q353 := (Tropic.Mag.plus _ _ _ _ q352 _ (@Tropic.Mag.weak q9 _ q34 q42 q23 _ q351 q22 _ (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) q335 (Tropic.Step.cmp_z _ _ _ _ q147)
       (Tropic.Mag.twoMark q9 q34)) :); have q354 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 q22 15 rfl rfl) _ _ q48 q126 q336 _ (Tropic.Mag.plus _ _ _ _ q337 _ q353) (@Tropic.checked q9 _ _ 15 rfl
       (@Eq.refl Bool true)) :); have q355 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q57 q112) q354 :); (Tropic.Mag.finish _ _ q355 :)
     exact Classical.byContradiction q356)
  obtain ⟨c,e⟩ := h u _ k v
  refine ⟨c,fun j => ?_⟩
  have b : hsum (fun i => u (c i) j) =ₐ[z.G.v]
      (Scale.sum (fun i => (x (c i)).pay j)).val :=
    Scale.sum_approx (by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J) (legal_auto p.tests J)) (legal_auto (fixed ℝ) J)) (Plot.app (lu J) (Plot.app (legal_ieval_const c J) ‹Plot x›)))
                           (legal_auto j J)) (fun i => a (c i) j)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   have q2 := @instSmallGRound _ qi1
   have q3 := @instSmallGPad _ qi1
   let q4 := Scale.sum fun i => Slip.pay (x (ieval c i)) j
   have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
   let q7 := Q 509999999
   let q8 := Slack 550000000
   let q9 := Tropic.Step.one q6
   have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   let q12 := Tropic.Step.zero q6
   have q14 := fun (q11 : Tropic.Good q6 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q6 true true q8) (Tropic.Op.ltNot q6 q12 q8) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q6 q8 true q11)
   have q15 := Tropic.Step.cmp_link q6 (Scale.v menuScale) q8 q9 (@And.right _ _ (@SlackS_cmp _)) q14
   let q16 := Ej 9
   let q17 := Ej 10
   let q18 := Slack 0
   let q19 := Ej 8
   let q20 := Scale.R.val (Scale.res z.G q17)
   let q21 := q17 - q20
   let q22 := Scale.R.val (Scale.res z.G q16)
   let q23 := q16 - q22
   let q24 := Q 510000000
   let q25 := Tropic.Step.cost q6 q24
   have q26 := instHFiniteHFin (EjN 10)
   let q27 := hsum fun i => ieval (ieval u (ieval c i)) j
   let q28 := Scale.R.val q4
   let q29 := q27 - q28
   let q30 := Tropic.Op.inv q6 q22
   let q31 := Scale.R.val (tier z 10) / Scale.R.val (tier z 9)
   let q32 := Tropic.Step.cost q6 (Scale.v menuScale)
   let q33 := max q27 0
   let q34 := q33 ^ 2
   let q35 := q19 ^ 2
   let q36 : (Hy ℝ) := hnatCast (hcard p.tests)
   let q37 := q36 * q35
   let q38 : (Hy ℝ) := hnatCast (EjN 10)
   let q39 := q38 * q37
   have q40 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 2 (Tropic.Step.cost q6 q8) 59 rfl rfl
   let q41 := Tropic.Mag.join q6 q7 q19
   let q42 := Scale.v z.G
   let q43 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q41 q16) q17) q8) q42
   have q44 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q43)
   have q45 := Tropic.Mag.marked _ _ _ _ _ q40 (Tropic.Mag.rightMark _ _ _ _ q44)
   have q46 := Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.weak q6 _ q43 _ q8 _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) _ _ q40 (@Tropic.Step.cost_lb q6 q8) q14 (@Tropic.Mag.twoMark q6 q43))
   have q47 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 59 rfl rfl))) _ q46
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 59 rfl rfl) q10 q15 _ q47 (@Tropic.checked q6 _ _ 59 rfl rfl)
   have q49 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q6 q43 _ q17 (@Tropic.Mag.leftMark q6 q43 _ q8 q44))
   have q50 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 4 (Tropic.Step.cost q6 q16) 59 rfl rfl
   have q51 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 8) 9 rfl)
   have q52 := @Iff.mp _ (¬Tropic.Cmp q6 q19 q16 q9) (@Iff.refl _) q51
   let q53 := Tropic.Step.two q6
   have q54 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q6 _ 3 q16 59 rfl rfl) _ _ q50 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q6 q43)
   have q55 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q49) _ q54
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 59 rfl rfl))) _ q55
   have q57 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 0 q9 59 rfl rfl
   have q58 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 3 q16 59 rfl rfl
   have q59 := Tropic.checked q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                      (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14
                                      (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h =>
     q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34)
     (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))))))) 59 rfl rfl
   have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q58 q52 q15 _ q56 q59
   have q61 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 9) 10 rfl)
   have q62 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q17 q9) (@Iff.refl _) q61
   have q63 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 5 q17 59 rfl rfl
   have q64 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 6 (Tropic.Step.cost q6 q17) 59 rfl rfl
   have q65 := Tropic.Mag.weak _ _ _ q53 _ _ q63 _ _ q64 (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q6 q43)
   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ q43 q17 _ (@Tropic.spot_intro q6 _ 6 _ 59 rfl rfl) (@Tropic.Mag.rightMark q6 q43 _ q17 (@Tropic.Mag.leftMark q6 q43 _ q8 q44))) _ q65
   have q67 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q66
   have q68 := Tropic.checked q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                      (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14
                                      (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h =>
     q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34)
     (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 5))))))) 59 rfl rfl
   have q69 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q63 q62 q15 _ q67 q68
   have q70 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q48 q60) q69
   have q71 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q6 q17 (Ej 50) q9) (@Iff.refl _) q71
   have q73 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 7 _ 59 rfl rfl) _ _ q57 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q72) (@Tropic.Mag.rightMark q6 q43 _ q42 (Tropic.Mag.rootMark q6 q43))
   have q74 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 7 (Ej 50) 59 rfl rfl
   have q75 := Tropic.checked q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16))
                                      (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                      (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14
                                      (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h =>
     q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34)
     (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))))) 59 rfl rfl
   have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q74 q72 q15 _ q73 q75
   have q77 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q43 _ q17 (@Tropic.Mag.leftMark q6 q43 _ q8 q44))
   have q78 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                         q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                         (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                         (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 9 (Tropic.Step.cost q6 q19) 59 rfl rfl
   have q79 := Tropic.Mag.marked _ _ _ _ _ q78 (Tropic.Mag.rightMark _ _ _ _ q77)
   have q80 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q79
   have q81 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 8 rfl)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q6 (Ej 0) q19 q9) (@Iff.refl _) q81
   have q83 := Tropic.Mag.weak _ _ _ q53 _ _ (@Tropic.spot_intro q6 _ 10 q19 59 rfl rfl) _ _ q78 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q43)
   have q85 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q86 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q87 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q85 q86
   have q88 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q19) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q19) q87
   have q89 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q19)) (Tropic.Op.leSub q6 (Ej 0) q19) (@And.left _ _ (@Ej_trigger _))
   have q90 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q6))
   have q92 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q85 q90 q91
   have q93 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q88 q89) q92
   have q94 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q97 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q85 q96
   have q98 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (Ej 0) q24)) (Tropic.Op.eqSub q6 (Ej 0) q24) (And.left (And.right (Ej_trigger 0)))
   have q99 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q100 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q101 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q99 q100
   have q102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q24) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q24) q101
   have q103 := Tropic.X.D.good _ _ q18 _ _ _ q102 (Tropic.Step.of_zero _ _ false q98)
   have q104 := And.right (And.right (And.right (Slack_growth 0)))
   have q105 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q18 q24)) (Tropic.Op.eqSub q6 q18 q24) q104
   have q106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q107 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q99 q106
   have q108 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q18 q24) (Tropic.X.NF.atom q6 q18) (Tropic.X.NF.atom q6 q24) q107
   have q109 := Tropic.X.D.good _ _ q18 _ _ _ q108 (Tropic.Step.of_zero _ _ true q105)
   have q110 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q111 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q99 q110 q91
   have q112 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q113 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q101 q112
   have q114 := Tropic.X.D.plus _ _ _ _ _ _ q103 (Tropic.X.D.negate _ _ _ _ _ q109 q111) q113
   have q115 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q116 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q117 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q115 q116
   have q119 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q122 := fun (q84 : ¬Tropic.Promo q6 true q18 q19) => have q95 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q18 _ q19 _ (Tropic.X.NF.atom q6 q19) q84) q94 :); have q118 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q95 q93 q97) q114 q117 :); have q120 := (Tropic.X.D.doneNeg _ _ _ _ _ q118 (Tropic.X.NF.atom q6 q18) q119 :);
     (@Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18) (Tropic.Op.ltNot q6 q12 q18) (@And.left _ _ (@Slack_growth _)) q120 :)
   have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
   have q124 := @Nat.le_of_ble_eq_true (Nat.succ 0) 550000000 rfl
   have q125 := @Iff.mp _ (¬Tropic.Cmp q6 q8 q18 q9) (@Iff.refl _) (Slack_gap q124)
   have q126 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 8 q18 59 rfl rfl
   have q127 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 10 q19 59 rfl rfl
   have q128 := Tropic.Mag.weak _ _ _ q53 _ _ q126 _ _ q127 q123 (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q43)
   have q129 := Tropic.Mag.plus _ _ _ _ q80 _ (Tropic.Mag.plus _ _ _ _ q83 _ q128)
   have q130 := Tropic.checked q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16))
                                       (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                       (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14
                                       (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h =>
     q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34)
     (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 9)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 8))))))) 59 rfl rfl
   have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q126 q125 q15 _ q129 q130
   have q132 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q76) q131
   have q134 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Ej 0) q19) q16) q17) q42)
   have q135 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q134)
   have q136 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q135)
   have q137 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q78 q136) _ (@Tropic.Mag.weak q6 _ _ q53 q19 _ q127 _ _ q78 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82) (@Tropic.Mag.twoMark q6 _))
   have q138 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q137
   have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q127 q82 q15 _ q138 (@Tropic.checked q6 _ _ 59 rfl rfl)
   have q140 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ q16 _ q50 (@Tropic.Mag.rightMark q6 _ _ q16 q135)) _
     (@Tropic.Mag.weak q6 _ _ q53 q16 _ q58 _ _ q50 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q52) (@Tropic.Mag.twoMark q6 _)))
   have q141 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q58 q52 q15 _ q140 q59
   have q142 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ (@Tropic.Mag.plus q6 _ _ _ (@Tropic.Mag.marked q6 _ _ q17 _ q64 (@Tropic.Mag.rightMark q6 _ _ q17 (Tropic.Mag.leftMark _ _ _ _ q134))) _
     (@Tropic.Mag.weak q6 _ _ q53 q17 _ q63 _ _ q64 (Tropic.Step.cost_lb q6 q17) (Tropic.Step.cmp_z _ _ _ _ q62) (@Tropic.Mag.twoMark q6 _)))
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q63 q62 q15 _ q142 q68
   have q144 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q141) q143
   have q145 := Tropic.Mag.joinOut _ _ _ _ q144 (@Tropic.Mag.forceOut q6 _ _ q17 q9 _ q57 _ _ q74 q72 q15 _ (@Tropic.Mag.weak q6 _ _ q42 _ _ q74 q9 _ q57 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q72)
     (@Tropic.Mag.rightMark q6 _ _ q42 q134)) q75)
   have q147 := fun (q133 : ¬Tropic.Cmp q6 q42 q17 q9) => have q146 := (Tropic.Mag.joinOut _ _ _ _ q145 (@Tropic.Mag.forceOut q6 _ _ q42 q9 _ q57 q17 _ q63 q133 q15 _ q142 q68) :); (Tropic.Mag.finish _ _ q146 :)
   have q148 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q17) (Classical.byContradiction q147)
   have q149 := @Iff.mp _ (¬Tropic.Cmp q6 q42 q9 q21) (@Iff.refl _) q148
   have q152 := Tropic.Mag.marked _ _ _ _ _ q40 (@Tropic.Mag.rightMark q6 _ q7 q8 (@Tropic.Mag.leftMark q6 _ _ q42 (@Tropic.Mag.rootMark q6 _)))
   have q153 := Tropic.Mag.plus _ _ _ _ q152 _ (@Tropic.Mag.weak q6 _ _ q53 q8 _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) _ _ q40 (@Tropic.Step.cost_lb q6 q8) q14 (@Tropic.Mag.twoMark q6 _))
   have q154 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q153
   have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) q10 q15 _ q154 (@Tropic.checked q6 _ _ 59 rfl rfl)
   have q156 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q17)) rfl
   have q158 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 12 q20 59 rfl rfl
   let q159 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q7 q8) q42
   have q160 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q159)
   have q166 := fun (q164 : ¬Tropic.Cmp q6 q42 q16 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q6 _ _ q42 q145 (@Tropic.Mag.forceOut q6 _ _ q42 q9 _ q57 q16 _ q58 q164 q15 _ q140 q59))
   have q167 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q16) (Classical.byContradiction q166)
   have q168 := @Iff.mp _ (¬Tropic.Cmp q6 q42 q9 q23) (@Iff.refl _) q167
   have q172 := @Nat.le_of_ble_eq_true (Nat.succ 509999999) 510000000 rfl
   have q173 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q24 q9) (@Iff.refl _) (Q_gap q172)
   have q175 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q159 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ (@Tropic.Mag.scaleLB q6 _ q159 q24 _ (@Tropic.spot_intro q6 _ 14 q25 59 rfl rfl))
   have q179 := fun (q177 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q12 q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q177)
   have q180 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 16 q7 59 rfl rfl
   have q181 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 17 (Tropic.Step.cost q6 q7) 59 rfl rfl
   have q182 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 q53 q7)
   have q183 := Tropic.Mag.weak _ _ _ q53 _ _ q180 _ _ q181 (Tropic.Step.cost_lb q6 q7) q179 (Tropic.Mag.leftMark _ _ _ _ q182)
   have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ q7 _ (@Tropic.spot_intro q6 _ 17 _ 59 rfl rfl) (@Tropic.Mag.rightMark q6 _ q53 q7 (@Tropic.Mag.rootMark q6 _))) _ q183
   have q185 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q184
   have q186 := @Iff.mp _ (¬Tropic.Cmp q6 q53 q7 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q187 := Tropic.checked q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16))
                                       (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                       (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14
                                       (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h =>
     q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34)
     (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 59 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 16))))))) 59 rfl rfl
   have q188 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q180 q186 q15 _ q185 q187
   have q191 := fun (q189 : Tropic.Good q6 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q189)
   have q195 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 14 q25 59 rfl rfl
   have q200 := fun (q176 : Tropic.Cmp q6 q53 q25 q9) => have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q25 59 rfl rfl) _ _ q57 q176 q191 (Tropic.Mag.leftMark _ _ _ _ q182) :); have q193 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ q192 :); have q194 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 14 q25 59 rfl rfl) _ q193
     (@Tropic.checked q6 _ _ 59 rfl rfl) :); have q196 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q195 q194) _ (@Tropic.Mag.weak q6 _ _ q53 q24 _ (@Tropic.spot_intro q6 _ 15 q24 59 rfl rfl) q25 _ q195
     (@Tropic.Step.cost_lb q6 q24) (Tropic.Step.cmp_z _ _ _ _ q173) (Tropic.Mag.leftMark _ _ _ _ q182)) :); have q197 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q196 :);
     have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (@Tropic.spot_intro q6 _ 15 q24 59 rfl rfl) q173 q15 _ q197 (@Tropic.checked q6 _ _ 59 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q198) :)
   have q201 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 15 q24 59 rfl rfl
   have q202 := Tropic.Mag.weak _ _ _ q53 _ _ q195 _ _ q201 (Tropic.Step.cost_ub _ _ q200) q191 (Tropic.Mag.twoMark q6 q159)
   let q207 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q208 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q207) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q210 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q207)
   have q211 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q209 q210
   have q212 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q16 q22) (Tropic.X.NF.atom q6 q16) (Tropic.X.NF.atom q6 q22) q211
   have q213 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q207 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q214 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q213 q209 q91
   have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q218 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q207)
   have q219 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q209 q218
   have q221 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q207 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q222 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q221 q86
   have q223 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q16) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q16) q222
   have q224 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q16)) (Tropic.Op.leSub q6 (Ej 0) q16) (@And.left _ _ (@Ej_trigger _))
   have q225 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q221 q90 q91
   have q226 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q24 _ _ _ q223 q224) q225
   have q227 := Tropic.X.D.good _ _ q24 _ _ _ q102 (Tropic.Step.of_zero _ _ false q98)
   have q228 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q229 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q90 q228
   have q230 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q207) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q231 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q229 q230
   have q232 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q221 q228
   have q258 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))
   have q259 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q20 _ _ _ 1 q258
   have q260 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q259 (@Eq.refl Bool true)
   have q261 := Tropic.X.NF.mul _ q20 _ q31 _ _ _ (Tropic.Op.divRow q6 q20 q22) (Tropic.X.NF.atom q6 q20) (Tropic.X.NF.atom q6 q30) q260
   have q262 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q263 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q264 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q262 q263
   have q265 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q28 q31) (Tropic.X.NF.atom q6 q28) q261 q264
   have q276 := Tropic.X.G.upper _ _ _ (XRTrop.val z.G (Scale.res z.G q16)) rfl
   have q278 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 19 q22 59 rfl rfl
   have q280 := Tropic.Mag.strong _ _ q159 _ _ _ q57 _ _ q63 q62 q15
   let q287 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q288 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) q287) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q289 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q287 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q290 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q291 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q289 q290
   have q292 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q17 q20) (Tropic.X.NF.atom q6 q17) (Tropic.X.NF.atom q6 q20) q291
   let q294 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q287
   have q296 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) q287 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q297 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q296 q290
   have q306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q307 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q308 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q306 q307
   have q309 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q27 q28) (Tropic.X.NF.atom q6 q27) (Tropic.X.NF.atom q6 q28) q308
   have q311 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q312 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q313 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q314 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q311 q312 q313
   have q315 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q316 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q317 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q315 q316
   have q318 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q33 q27) (Tropic.X.NF.atom q6 q33) (Tropic.X.NF.atom q6 q27) q317
   have q319 := Tropic.X.D.good _ true q31 false _ _ q318 (Tropic.Op.maxX q6 q27 q12)
   have q321 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q322 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q323 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q324 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q322 q323
   have q326 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q327 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q20 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q30
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q328 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q326 q327
   have q334 := Tropic.Step.square q6 q33 q34 (Tropic.Op.powTwo q6 q33)
   have q335 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   have q336 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q19 _ _ _ 1 1 q335
   have q337 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q336 rfl
   have q338 := Tropic.X.NF.mul _ q19 q19 q35 _ _ _ (Tropic.Op.powTwo q6 q19) (Tropic.X.NF.atom q6 q19) (Tropic.X.NF.atom q6 q19) q337
   let q339 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q19 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))
   let q340 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) q339
   let q341 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q340
   have q342 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q339
   have q343 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q36 _ _ _ 1 q342
   have q344 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
   have q345 := Tropic.X.NF.mul q6 q36 q35 q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q339) q341 (@Eq.refl (Hy ℝ) q37) (Tropic.X.NF.atom q6 q36) q338 q344
   let q346 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) q340)
   have q347 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q6) q340
   have q348 := @Cash.Proof.preL _ (Tropic.X.NF.setup q6) q38 _ _ _ 1 q347
   have q349 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q348 rfl
   have q350 := Tropic.X.NF.mul q6 q38 q37 q39 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) q341 q346 (@Eq.refl
     (Hy ℝ) q39) (Tropic.X.NF.atom q6 q38) q345 q349
   have q352 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) q340) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q353 := @Cash.Proof.preB _ (Tropic.X.NF.setup q6) q33 _ _ _ 1 1 q335
   have q354 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q6) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q353 rfl
   have q355 := Tropic.X.NF.mul q6 q33 q33 q34 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre
     (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.Op.powTwo q6 q33) (Tropic.X.NF.atom q6 q33) (Tropic.X.NF.atom q6 q33) q354
   have q356 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) q340) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q357 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q358 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q356 q357
   have q359 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q34 q39) q355 q350 q358
   have q360 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q34 q39)) (Tropic.Op.leSub q6 q34 q39) (e j)
   have q361 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q362 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q361 q356 q91
   have q363 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q34 _ _ _ q359 q360) q362
   have q364 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q365 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q356 q364
   have q367 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q373 := Tropic.Mag.marked _ _ _ _ _ q40 (@Tropic.Mag.rightMark q6 _ q41 q8 (@Tropic.Mag.leftMark q6 _ _ q16 (@Tropic.Mag.rootMark q6 _)))
   have q374 := Tropic.Mag.plus _ _ _ _ q373 _ (@Tropic.Mag.weak q6 _ _ q53 q8 _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) _ _ q40 (@Tropic.Step.cost_lb q6 q8) q14 (@Tropic.Mag.twoMark q6 _))
   have q375 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q374
   have q376 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) q10 q15 _ q375 (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true))
   let q377 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q41 q8) q16
   have q378 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q377)
   have q379 := Tropic.Mag.weak _ _ _ q53 _ _ q58 _ _ q50 (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q52) (Tropic.Mag.twoMark q6 q377)
   have q380 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q50 q378) _ q379
   have q381 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q380
   have q382 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q58 q52 q15 _ q381 q59
   have q383 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q6 q377 _ q16 (Tropic.Mag.rootMark q6 q377))
   have q384 := Tropic.Mag.marked _ _ _ _ _ q78 (Tropic.Mag.rightMark _ _ _ _ q383)
   have q385 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q377 _ (@Tropic.Mag.ofOne q6 _ _ q57)) _ q384
   have q386 := Tropic.Mag.plus _ _ _ _ q385 _ (@Tropic.Mag.plus q6 _ q377 _ (@Tropic.Mag.weak q6 _ q377 q53 q19 _ q127 _ _ q78 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 q377)) _
     (@Tropic.Mag.weak q6 _ q377 q53 q18 _ q126 q19 _ q127 q123 (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q377)))
   have q387 := Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q126 q125 q15 _ q386 q130
   have q388 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q376 q382) q387
   have q392 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 24 q33 59 rfl rfl
   have q393 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 25 q34 59 rfl rfl
   have q400 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 27 q36 59 rfl rfl
   have q401 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 26 q35 59 rfl rfl
   have q402 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 28 q37 59 rfl rfl
   have q412 := fun (q410 : Tropic.Good q6 false false q32) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q410)
   have q419 := fun (q409 : Tropic.Cmp q6 q53 q32 q9) => have q413 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 22 q32 59 rfl rfl) _ _ q57 q409 q412 (Tropic.Mag.leftMark _ _ _ _ q182) :); have q414 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ q413 :); have q415 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 22 q32 59 rfl rfl) _ q414 (@Tropic.checked q6 _ _ 59 rfl
     (@Eq.refl Bool true)) :); have q416 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) _ _ q57 (@And.right _ _ (@SlackS_cmp _)) q14 q415 :); have q417 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _
     (@Tropic.spot_intro q6 _ 1 q8 59 rfl rfl) q10 q15 _ q416 (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q188 q417) :)
   have q420 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 22 q32 59 rfl rfl
   have q421 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 23 (Scale.v menuScale) 59 rfl rfl
   have q422 := Tropic.Mag.weak _ _ _ q53 _ _ q420 _ _ q421 (Tropic.Step.cost_ub _ _ q419) q412 (Tropic.Mag.twoMark q6 q377)
   have q423 := Tropic.Mag.plus _ _ _ _ q422 _ (@Tropic.Mag.weak q6 _ q377 q8 _ _ q421 q9 _ q57 (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_link q6 q53 q32 _ (Tropic.Step.cost_ub _ _ q419) q412) (@Tropic.Mag.rightMark q6 q377 q41 q8
     (@Tropic.Mag.leftMark q6 q377 _ q16 (Tropic.Mag.rootMark q6 q377))))
   have q424 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q377 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ q423
   have q425 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 22 q32 59 rfl rfl) _ q424 (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true))
   have q441 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q442 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q443 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q441 q442
   have q444 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 q38 q17) (Tropic.X.NF.atom q6 q38) (Tropic.X.NF.atom q6 q17) q443
   have q445 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q38 q17) (@EjN_cast _))
   have q446 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q447 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q446 q441 q91
   have q448 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q38 _ _ _ q444 q445) q447
   have q449 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q450 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q289 q449 q91
   have q452 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q453 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q441 q452
   have q454 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) q294 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q455 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q453 q454
   have q456 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q457 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q289 q456
   have q459 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q470 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q43 q53 q32 _ q420 _ _ q421 (Tropic.Step.cost_ub _ _ q419) q412 (Tropic.Mag.twoMark q6 q43)) _ (@Tropic.Mag.weak q6 _ q43 q8 _ _ q421 q9 _ q57 (@And.left _ _ (@SlackS_cmp _))
     (@Tropic.Step.cmp_link q6 q53 q32 _ (Tropic.Step.cost_ub _ _ q419) q412) (Tropic.Mag.rightMark _ _ _ _ q44))
   have q471 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ q470
   have q472 := Tropic.Mag.forceMark _ _ _ _ _ q420 _ q471 (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true))
   have q476 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q43 _ (@Tropic.Mag.times q6 _ q43 _ q83 2) _ (@Tropic.Mag.times q6 _ q43 _ (Tropic.Mag.marked _ _ _ _ _ q50 q49) 2)) _ (@Tropic.Mag.plus q6 _ q43 _
     (@Tropic.Mag.times q6 _ q43 _ q54 2) _ (@Tropic.Mag.times q6 _ q43 _ (@Tropic.Mag.strong q6 _ q43 q16 q9 _ q57 q17 _ q63 q62 q15) 2))
   have q484 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q485 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q221 q484
   have q494 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q306 q327
   have q499 := Tropic.spot_intro q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h =>
                                          q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9
                                          (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23)
                                          (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18
     (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33)
     fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) 31 q28 59 rfl rfl
   have q508 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q509 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q289 q508
   have q511 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q441 q100
   have q512 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q6 (Ej 0) q17) (Tropic.X.NF.atom q6 (Ej 0)) (Tropic.X.NF.atom q6 q17) q511
   have q513 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Ej 0) q17)) (Tropic.Op.leSub q6 (Ej 0) q17) (@And.left _ _ (@Ej_trigger _))
   have q514 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q90 q441 q91
   have q515 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q18 _ _ _ q512 q513) q514
   have q516 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q517 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q518 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) (Ej 0) (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q519 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q516 q517 q518
   have q520 := Tropic.X.D.plus _ _ _ _ _ _ q515 (Tropic.X.D.negate _ _ _ _ _ q109 q111) q519
   have q521 := @Cash.Proof.both _ (Tropic.X.NF.setup q6) _ _ _ _ _ _ _ q90 q99 q91
   have q522 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q17 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))))
   have q523 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q521 q522
   have q524 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
   have q525 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q6) _ _ _ _ _ q441 q524
   have q534 := fun (q1 : ¬q4 ≤ tier z 10 / tier z 9) => have q268 := (fun (q266 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q28 q31)) => q1 (@Iff.mpr _ _ (@RTrop.le _ q4 _) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q28 q31)
     (@Tropic.Step.sign_cover q6 _ q266))) :); have q269 := (Tropic.X.D.good _ _ q31 _ _ _ q265 (Classical.byContradiction q268) :); have q505 := (fun (q151 : Tropic.Promo q6 true q18 q20) => have q157 := (Tropic.Step.cmp_link _ q53 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q151) (Tropic.Step.cmp_z _ _ _ _ q125) :); have q161 := (Tropic.Mag.weak q6
     ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16)) (Tropic.fork q6 5
          (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q18) fun h =>
          Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19
     (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32)
     fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38)
     (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) q159 q42 q20 (Tropic.Pack.spot (Nat.pow 59 12)) q158 q9 (Tropic.Pack.spot (Nat.pow 59 0)) q57 q156 q157 q160 :); have q162 := (Tropic.Mag.weak _ _ _ q53 _ _ q126 _ _ q158
     (Tropic.Step.promo_cmp _ _ _ _ q151) (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q159) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q126 q125 q15 _ (Tropic.Mag.plus _ _ _ _ q161 _ q162)
     (@Tropic.checked q6 _ _ 59 rfl rfl) :); have q206 := (fun (q171 : Tropic.Promo q6 true q24 q23) => have q174 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q171) (Tropic.Step.cmp_z _ _ _ _ q173) :);
     have q203 := (Tropic.Mag.plus _ _ _ _ q202 _ (@Tropic.Mag.weak q6 _ q159 q53 q24 _ q201 q23 _ (@Tropic.spot_intro q6 _ 13 q23 59 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q171) (Tropic.Step.cmp_z _ _ _ _ q173)
     (Tropic.Mag.twoMark q6 q159)) :); have q204 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 13 q23 59 rfl rfl) _ _ q57 q168 q174 _ (Tropic.Mag.plus _ _ _ _ q175 _ q203) (@Tropic.checked q6 _ _ 59 rfl rfl) :);
     have q205 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q163) q204 :); (Tropic.Mag.finish _ _ q205 :) :); have q215 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q6 q24 true q23 q208 q212 q206) q214 :);
     have q236 := (fun (q170 : ¬Tropic.Promo q6 true q24 q22) => have q216 := (Tropic.X.D.lack q6 q24 true q22 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q22 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q22) q170 :); have q220 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q216 q217) q215 q219 :); have q233 := (Tropic.X.D.plus _ _ _ _ _ _ q220
     (Tropic.X.D.plus _ _ _ _ _ _ q227 q226 q231) q232 :); have q234 := (Tropic.X.D.doneNeg _ _ _ _ _ q233 (Tropic.X.NF.atom q6 q24) q99 :); (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 q12 q24) (@And.left _ _
     (@Q_large _)) q234 :) :); have q238 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q126 q125 q15 _ (@Tropic.Mag.plus q6 _ q43 _ (@Tropic.Mag.weak q6 _ q43 q42 q20 _ q158 q9 _ q57 q156 q157 (@Tropic.Mag.rightMark q6 q43 _ q42
     (Tropic.Mag.rootMark q6 q43))) _ (@Tropic.Mag.weak q6 _ q43 q53 q18 _ q126 q20 _ q158 (Tropic.Step.promo_cmp _ _ _ _ q151) (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q43))) (@Tropic.checked q6 _ _ 59 rfl rfl) :);
     have q239 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q76) q238 :); have q248 := (fun (q244 : ¬Tropic.Cmp q6 q53 q24 q22) => have q245 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.plus q6 _ q24 _ _ _
     (@Tropic.X.D.negate q6 _ q24 _ _ (@Tropic.X.D.small q6 _ q24 _ q22 _ (Tropic.X.NF.atom q6 q22) q244) q217) q215 q219) (Tropic.X.D.plus _ _ _ _ _ _ q227 q226 q231) q232 :); have q246 := (Tropic.X.D.doneNeg _ _ _ _ _ q245
     (Tropic.X.NF.atom q6 q24) q99 :); (@Iff.mp (0 < q24) (¬Tropic.Good q6 true true q24) (Tropic.Op.ltNot q6 q12 q24) (@And.left _ _ (@Q_large _)) q246 :) :); have q250 := (fun (q243 : Tropic.Good q6 false false q30) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q248) (Tropic.Step.cmp_z _ _ _ _ q173) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 q22 q30 rfl _ _) q243) :); have q253 := (fun (q251 : ¬Tropic.Good q6 true false q20) =>
     Tropic.Step.promo_sign _ _ _ _ q151 (Tropic.Step.sign_cover _ _ q251) :); have q256 := (fun (q254 : ¬Tropic.Good q6 true false q30) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q236) (@Iff.mp _ _
     (@Tropic.Step.inv_good q6 q22 q30 rfl _ _) (@Tropic.Step.sign_cover q6 q30 q254)) :); have q257 := (Tropic.Step.prod_sign q6 q20 q30 q31 (Tropic.Op.divRow q6 q20 q22) false false (Classical.byContradiction q253)
     (Classical.byContradiction q256) :); have q271 := (Tropic.Step.prod_nz _ q20 _ q31 (Tropic.Op.divRow q6 q20 q22) q157 q250 :); have q273 := (Tropic.Mag.ofUnit _ _ q159 _ (@Tropic.Mag.negUnit q6 _ _
     (@Tropic.Mag.ofMul q6 _ q20 _ q158 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) q31 _ (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) (Tropic.Op.divRow q6 q20 q22) q271)) :); have q274 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q6 _ q159 _ (@Tropic.Mag.ofInv q6 _ q22 _ (@Tropic.spot_intro q6 _ 19 q22 59 rfl rfl) q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) rfl (@Tropic.Step.cmp_link q6 q53 q24 q22 (Classical.byContradiction q248)
     (Tropic.Step.cmp_z _ _ _ _ q173)))) _ q273 :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q159 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ q274 :); have q277 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q248) (Tropic.Step.cmp_z _ _ _ _ q173) :); have q279 := (Tropic.Mag.weak q6
     ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 q8) fun h => q16)) (Tropic.fork q6 5
          (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q18) fun h =>
          Tropic.Step.cost q6 q19) (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14 (fun h => q25) fun h => q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19
     (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h => q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32)
     fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h => q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38)
     (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) q159 q42 q22 (Tropic.Pack.spot (Nat.pow 59 19)) q278 q9 (Tropic.Pack.spot (Nat.pow 59 0)) q57 q276 q277 q160 :); have q286 := (fun (q282 : Tropic.Cmp q6 q53 q17 q21) =>
     have q283 := (Tropic.Step.cmp_link _ _ _ _ q282 (Tropic.Step.cmp_z _ _ _ _ q62) :); have q284 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) _ _ q57 q149 q283 _ (@Tropic.Mag.plus q6 _ q159 _ q280 _
     (@Tropic.Mag.weak q6 _ q159 q53 q17 _ q63 q21 _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) q282 (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q6 q159))) (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :);
     have q285 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q163) q284 :); (Tropic.Mag.finish _ _ q285 :) :); have q293 := (Tropic.X.D.small q6 false q17 false q21 q288 q292 q286 :); have q299 := (fun
     (q281 : ¬Tropic.Cmp q6 q53 q17 q20) => have q295 := (Tropic.X.D.small q6 false q17 false q20 q294 (Tropic.X.NF.atom q6 q20) q281 :); have q298 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q295 q293 q297)
     (Tropic.X.NF.atom q6 q17) :); (Tropic.Step.cmp_z _ _ _ _ q62 q298 :) :); have q300 := (Tropic.Mag.weak _ _ _ _ _ _ q63 _ _ q158 (Classical.byContradiction q299) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q6 q159) :);
     have q305 := (fun (q270 : Tropic.Promo q6 false q31 q29) => have q272 := (Tropic.Step.cmp_link _ q53 _ _ (Tropic.Step.promo_cmp _ _ _ _ q270) q271 :); have q301 := (Tropic.Mag.plus _ _ _ _ q300 _ (@Tropic.Mag.weak q6 _ q159 q53 q31 _
     (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) q29 _ (@Tropic.spot_intro q6 _ 18 q29 59 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q270) q271 (Tropic.Mag.twoMark q6 q159)) :); have q302 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q279 _ q280) _ q301 :); have q303 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 18 q29 59 rfl rfl) _ _ q57 (@Iff.mp _ _ (@Iff.refl _) b) q272 _ (Tropic.Mag.plus _ _ _ _ q275 _ q302)
     (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :); have q304 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q163) q303 :); (Tropic.Mag.finish _ _ q304 :) :); have q310 := (Tropic.X.D.lack q6 q31 false q29
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q6) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q6))))) q309 q305 :); have q332 := (fun
     (q242 : ¬Tropic.Cmp q6 q53 q31 q33) => have q320 := (Tropic.X.D.small q6 true q31 true q33 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q6) q33 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q6)))) (Tropic.X.NF.atom q6 q33) q242 :); have q325 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q320 q321) q319 q324 :); have q329 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q269 q310 q314) q325 q328 :); have q330 := (Tropic.Step.sign_zero _ _ q257 (Tropic.X.D.doneNeg _ _ _ _ _ q329 q261 q262) :); (Tropic.Step.prod_nz _ q20 _ q31
     (Tropic.Op.divRow q6 q20 q22) q157 q250 q330 :) :); have q333 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q332) q271 :); have q370 := (fun (q241 : ¬Tropic.Cmp q6 q53 q34 q39) =>
     have q351 := (Tropic.X.D.small q6 true q34 true q39 q346 q350 q241 :); have q366 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q351 q352) q363 q365 :); have q368 := (Tropic.Step.sign_zero _ _ q334
     (Tropic.X.D.doneNeg _ _ _ _ _ q366 q355 q367) :); (Tropic.Step.prod_nz q6 q33 q33 q34 (Tropic.Op.powTwo q6 q33) q333 q333 q368 :) :); have q371 := (Tropic.Step.prod_nz q6 q33 q33 q34 (Tropic.Op.powTwo q6 q33) q333 q333 :);
     have q389 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q377 _ (@Tropic.Mag.ofInv q6 _ q22 _ q278 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) rfl q277)) 2 :); have q390 := (Tropic.Mag.ofUnit _ _ q377 _
     (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofMul q6 _ q20 _ q158 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) q31 _ (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) (Tropic.Op.divRow q6 q20 q22) q271)) :);
     have q391 := (Tropic.Mag.plus _ _ _ _ q389 _ (Tropic.Mag.times _ _ _ _ q390 2) :); have q394 := (Tropic.Mag.ofMul _ _ _ _ q392 _ _ q392 _ _ q393 (Tropic.Op.powTwo q6 q33) q371 :); have q395 := (Tropic.Mag.ofUnit _ _ q377 _
     (Tropic.Mag.negUnit _ _ _ q394) :); have q396 := (Tropic.Mag.plus _ _ _ _ q395 _ (@Tropic.Mag.ofUnit q6 _ q377 _ (@Tropic.Mag.ofMul q6 _ q19 _ q127 q19 _ q127 q35 _ (@Tropic.spot_intro q6 _ 26 q35 59 rfl rfl) (Tropic.Op.powTwo q6 q19)
     (@Tropic.Step.prod_nz q6 q19 q19 q35 (Tropic.Op.powTwo q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Step.cmp_z _ _ _ _ q82)))) :); have q399 := (fun (q397 : Tropic.Good q6 false false q37) => Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q370) q371 (Tropic.Step.prod_right q6 q38 q37 q39 rfl q397) :); have q403 := (Tropic.Mag.ofMul _ _ _ _ q400 _ _ q401 _ _ q402 (@Eq.refl (Hy ℝ) q37) q399 :); have q404 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q377 _ q403) _ (@Tropic.Mag.ofUnit q6 _ q377 _ (@Tropic.Mag.ofMul q6 _ q38 _ (@Tropic.spot_intro q6 _ 29 q38 59 rfl rfl) q37 _ q402 q39 _ (@Tropic.spot_intro q6 _ 30 q39 59 (@Eq.refl (Hy ℝ) q39) rfl) (@Eq.refl
     (Hy ℝ) q39) (@Tropic.Step.cmp_link q6 q53 q34 q39 (Classical.byContradiction q370) q371))) :); have q408 := (fun (q405 : Tropic.Good q6 false false q36) => have q406 := (Tropic.Step.prod_right q6 q38 q37 q39 rfl
     (Tropic.Step.prod_left q6 q36 q35 q37 rfl q405) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q370) q371 q406 :) :); have q426 := (Tropic.Mag.weak _ _ _ _ _ _ q400 _ _ q57 (@count_size _ qi1 m p) q408 q425 :);
     have q427 := (Tropic.Mag.plus _ _ _ _ q426 _ (@Tropic.Mag.times q6 _ q377 _ q384 2) :); have q428 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q391 _ q396) _ (Tropic.Mag.plus _ _ _ _ q404 _ q427) :);
     have q429 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q377 _ (@Tropic.Mag.times q6 _ q377 _ (@Tropic.Mag.weak q6 _ q377 q53 q19 _ q127 _ _ q78 (Tropic.Step.cost_lb q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82)
     (Tropic.Mag.twoMark q6 q377)) 2) _ (@Tropic.Mag.times q6 _ q377 _ (Tropic.Mag.marked _ _ _ _ _ q50 q378) 2)) _ (@Tropic.Mag.plus q6 _ q377 _ (@Tropic.Mag.times q6 _ q377 _ q379 2) _ (@Tropic.Mag.weak q6 _ q377 q53 q17 _ q63 q20 _ q158
     (Classical.byContradiction q299) (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q6 q377))) :); have q433 := (fun (q431 : Tropic.Good q6 false false q38) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q370) q371
     (Tropic.Step.prod_left q6 q38 q37 q39 rfl q431) :); have q465 := (Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofInv q6 _ q22 _ q278 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) rfl q277)) 2 :);
     have q466 := (Tropic.Mag.ofUnit _ _ q43 _ (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofMul q6 _ q20 _ q158 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) q31 _ (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl)
     (Tropic.Op.divRow q6 q20 q22) q271)) :); have q467 := (Tropic.Mag.plus _ _ _ _ q465 _ (Tropic.Mag.times _ _ _ _ q466 2) :); have q468 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ (Tropic.Mag.negUnit _ _ _ q394)) _
     (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofMul q6 _ q19 _ q127 q19 _ q127 q35 _ q401 (Tropic.Op.powTwo q6 q19) (@Tropic.Step.prod_nz q6 q19 q19 q35 (Tropic.Op.powTwo q6 q19) (Tropic.Step.cmp_z _ _ _ _ q82)
     (Tropic.Step.cmp_z _ _ _ _ q82)))) :); have q469 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q43 _ q403) _ (@Tropic.Mag.ofUnit q6 _ q43 _ (@Tropic.Mag.ofMul q6 _ q38 _
     (@Tropic.spot_intro q6 _ 29 q38 59 rfl rfl) q37 _ q402 q39 _ (@Tropic.spot_intro q6 _ 30 q39 59 (@Eq.refl (Hy ℝ) q39) rfl) (@Eq.refl (Hy ℝ) q39) (@Tropic.Step.cmp_link q6 q53 q34 q39 (Classical.byContradiction q370) q371))) :);
     have q473 := (Tropic.Mag.weak _ _ _ _ _ _ q400 _ _ q57 (@count_size _ qi1 m p) q408 q472 :); have q474 := (Tropic.Mag.plus _ _ _ _ q473 _ (@Tropic.Mag.times q6 _ q43 _ q79 2) :); have q475 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q467 _ q468) _ (Tropic.Mag.plus _ _ _ _ q469 _ q474) :); have q477 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q43 _ (@Tropic.Mag.weak q6 _ q43 q53 q17 _ q63 q20 _ q158 (Classical.byContradiction q299)
     (Tropic.Step.cmp_z _ _ _ _ q62) (Tropic.Mag.twoMark q6 q43)) 2) _ (@Tropic.Mag.times q6 _ q43 _ (@Tropic.Mag.weak q6 _ q43 q53 q31 _ (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) q33 _ q392 (Classical.byContradiction q332) q271
     (Tropic.Mag.twoMark q6 q43)) 2) :); have q482 := (fun (q237 : Tropic.Promo q6 true q22 q16) => have q430 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q377 _ (@Tropic.Mag.weak q6 _ q377 q53 q31 _
     (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) q33 _ q392 (Classical.byContradiction q332) q271 (Tropic.Mag.twoMark q6 q377)) 2) _ (@Tropic.Mag.times q6 _ q377 _ (@Tropic.Mag.weak q6 _ q377 q53 q22 _ q278 q16 _ q58
     (@Tropic.Step.promo_cmp q6 q22 q16 _ q237) q277 (Tropic.Mag.twoMark q6 q377)) 2) :); have q439 := (fun (q372 : Tropic.Cmp q6 q53 q38 q20) => have q434 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 29 q38 59 rfl rfl) _ _ q158 q372 q433 (Tropic.Mag.twoMark q6 q377) :); have q435 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 _ q377 q53 q34 _ q393 q39 _ (@Tropic.spot_intro q6 _ 30 q39 59 (@Eq.refl
     (Hy ℝ) q39) rfl) (Classical.byContradiction q370) q371 (Tropic.Mag.twoMark q6 q377)) _ q434 :); have q436 := (Tropic.Mag.plus _ _ _ _ q429 _ (Tropic.Mag.plus _ _ _ _ q430 _ q435) :);
     have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _ q57 _ _ q63 q62 q15 _ (Tropic.Mag.plus _ _ _ _ q428 _ q436) (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q388 q437) :) :);
     have q440 := (Tropic.X.D.small q6 true q38 true q20 q294 (Tropic.X.NF.atom q6 q20) q439 :); have q463 := (fun (q240 : ¬Tropic.Promo q6 true q38 q21) => have q451 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack _ _ _ _ _ q292 q240) q450 :); have q458 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q440 q296) (Tropic.X.D.plus _ _ _ _ _ _ q451 q448 q455) q457 :); have q460 := (Tropic.X.D.doneNeg _ _ _ _ _ q458
     (Tropic.X.NF.atom q6 q38) q459 :); have q461 := (Tropic.Step.sign_zero q6 q38 (trop_hnatCast (EjN 10)) q460 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q370) q371 (Tropic.Step.prod_left q6 q38 q37 q39 rfl q461) :) :);
     have q464 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q463) :); have q478 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 _ q43 _ (@Tropic.Mag.weak q6 _ q43 q53 q22 _ q278 q16 _ q58
     (@Tropic.Step.promo_cmp q6 q22 q16 _ q237) q277 (Tropic.Mag.twoMark q6 q43)) 2) _ (@Tropic.Mag.plus q6 _ q43 _ (@Tropic.Mag.weak q6 _ q43 q53 q34 _ q393 q39 _ (@Tropic.spot_intro q6 _ 30 q39 59 (@Eq.refl (Hy ℝ) q39) rfl)
     (Classical.byContradiction q370) q371 (Tropic.Mag.twoMark q6 q43)) _ (@Tropic.Mag.weak q6 _ q43 q53 q38 _ (@Tropic.spot_intro q6 _ 29 q38 59 rfl rfl) q21 _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) q464 q433
     (Tropic.Mag.twoMark q6 q43))) :); have q479 := (Tropic.Mag.plus _ _ _ _ q476 _ (Tropic.Mag.plus _ _ _ _ q477 _ q478) :); have q480 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) _ _ q57 q149
     (Tropic.Step.cmp_link _ q53 _ _ q464 q433) _ (Tropic.Mag.plus _ _ _ _ q475 _ q479) (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q480) :) :);
     have q483 := (Tropic.X.D.lack q6 q22 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q6) (⟨1, 0, 0⟩) q207) (Tropic.X.NF.atom q6 q16) q482 :); have q489 := (fun (q169 : ¬Tropic.Promo q6 false q22 q23) =>
     have q486 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q483 q213) (Tropic.X.D.lack _ _ _ _ _ q212 q169) q485 :); have q487 := (Tropic.X.D.doneNeg _ _ _ _ _ q486 (Tropic.X.NF.atom q6 q22) q209 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q236) q487 :) :); have q490 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q489) :); have q491 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ q159 _
     (@Tropic.Mag.negUnit q6 _ _ (@Tropic.Mag.ofOne q6 _ _ q57))) _ (@Tropic.Mag.ofUnit q6 _ q159 _ (@Tropic.Mag.ofInv q6 _ q22 _ q278 q30 _ (@Tropic.spot_intro q6 _ 20 q30 59 rfl rfl) rfl q277)) :); have q497 := (fun
     (q492 : ¬Tropic.Promo q6 true q31 q28) => have q493 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q6 q31 _ q28 _ (Tropic.X.NF.atom q6 q28) q492) q312 :); have q495 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q493 q269 q494) q261 q262 :); (Tropic.Step.prod_nz _ q20 _ q31 (Tropic.Op.divRow q6 q20 q22) q157 q250 (Tropic.Step.sign_zero _ _ q257 q495) :) :); have q498 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q497) :); have q500 := (Tropic.Mag.weak q6 ({ base := 59, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => q8) (Tropic.fork q6 2
                                                                                (fun h => Tropic.Step.cost q6 q8) fun h => q16)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q16) fun h => q17) (Tropic.fork q6 6
                                                                                (fun h => Tropic.Step.cost q6 q17) fun h => Ej 50))) (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q18) fun h => Tropic.Step.cost q6 q19)
                                                                                (Tropic.fork q6 10 (fun h => q19) fun h => q21)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q20) fun h => q23) (Tropic.fork q6 14 (fun h => q25) fun h =>
                                                                                q24)))) (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q7) fun h => Tropic.Step.cost q6 q7) (Tropic.fork q6 18 (fun h =>
     q29) fun h => q22)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => q30) fun h => q31) (Tropic.fork q6 22 (fun h => q32) fun h => Scale.v menuScale))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q33) fun h =>
     q34) (Tropic.fork q6 26 (fun h => q35) fun h => q36)) (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q37) fun h => q38) (Tropic.fork q6 30 (fun h => q39) fun h => q28)))) }) q159 q42 q28 (Tropic.Pack.spot (Nat.pow 59 31)) q499 q9
     (Tropic.Pack.spot (Nat.pow 59 0)) q57 (Tropic.X.G.upper _ _ _ (XRTrop.val z.G q4) rfl) (Tropic.Step.cmp_link _ q53 _ _ q498 q271) q160 :); have q501 := (Tropic.Mag.plus _ _ _ _ q491 _ (Tropic.Mag.plus _ _ _ _ q273 _ q500) :);
     have q502 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 _ q159 _ q280 _ (@Tropic.Mag.weak q6 _ q159 q53 q31 _ (@Tropic.spot_intro q6 _ 21 q31 59 rfl rfl) q28 _ q499 q498 q271 (Tropic.Mag.twoMark q6 q159))) _
     (@Tropic.Mag.plus q6 _ q159 _ q300 _ (@Tropic.Mag.weak q6 _ q159 q53 q22 _ q278 q23 _ (@Tropic.spot_intro q6 _ 13 q23 59 rfl rfl) q490 q277 (Tropic.Mag.twoMark q6 q159))) :); have q503 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q6 _ 13 q23 59 rfl rfl) _ _ q57 q168 (Tropic.Step.cmp_link _ q53 _ _ q490 q277) _ (Tropic.Mag.plus _ _ _ _ q501 _ q502) (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :);
     have q504 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q163) q503 :); (Tropic.Mag.finish _ _ q504 :) :); have q506 := (Tropic.X.D.lack q6 q18 true q20 q294 (Tropic.X.NF.atom q6 q20) q505 :); have q529 := (fun
     (q150 : ¬Tropic.Promo q6 true q18 q21) => have q507 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q292 q150) q450 :); have q510 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q506 q296) q507 q509 :);
     have q526 := (Tropic.X.D.plus _ _ _ _ _ _ q510 (Tropic.X.D.plus _ _ _ _ _ _ q103 q520 q523) q525 :); have q527 := (Tropic.X.D.doneNeg _ _ _ _ _ q526 (Tropic.X.NF.atom q6 q18) q119 :); (@Iff.mp (0 < q18) (¬Tropic.Good q6 true true q18)
     (Tropic.Op.ltNot q6 q12 q18) (@And.left _ _ (Slack_growth 0)) q527 :) :); have q530 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q529) :); have q531 := (Tropic.Step.cmp_link _ q53 _ _ q530
     (Tropic.Step.cmp_z _ _ _ _ q125) :); have q532 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) _ _ q57 q149 q531 _ (@Tropic.Mag.plus q6 _ q43 _
     (@Tropic.Mag.strong q6 _ q43 q8 q9 _ q57 q18 _ q126 q125 q15) _ (@Tropic.Mag.weak q6 _ q43 q53 q18 _ q126 q21 _ (@Tropic.spot_intro q6 _ 11 q21 59 rfl rfl) q530 (Tropic.Step.cmp_z _ _ _ _ q125) (Tropic.Mag.twoMark q6 q43)))
     (@Tropic.checked q6 _ _ 59 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q532) :)
   exact Classical.byContradiction q534)

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Bundle
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Drop
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Chime
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Pivot
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Cool
public import OAI.NumberTheory.EllipticRank.XTR.Reef.Locate

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Reef
open NSA Growth Tally
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}
open HX HX.Obj ScaleSeq OAI.NumberTheory.EllipticRank.SAM
open Current
open Kayak

open Grid Pier

/-- Add three extra columns (for binary incidences, pivoting). -/
def Aug (U : NSA.Obj.{0}) : NSA.Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) ⊕ Fin 3) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U)
def Solo : NSA.Obj.{0} := fixed Unit

theorem augment (U : NSA.Obj.{0}) [locTier.Small U] (l : Menu U)
    (small : locTier.Mod (HFinset.card l)) :
    ∃ (A : NSA.Obj.{0}) (_ : locTier.Small A) (w : Grid U Solo A Reed Reed)
      (p : Pier A) (f : Menu A),
      (∀ a, HFinset.card (block w a) = HFinset.card a) ∧
      (∀ a, Off (pair p) (block w a)) ∧ locTier.Mod (HFinset.card f) ∧
      braid p ∈ f ∧ ∀ g, g ∈ l → push w g ∈ f := by
  have hu : HFinite U := inferInstance
  have ma : locTier.Small (Aug U) := by
    have c : hcard (Aug U) = hcard U + 3 := by (suffices q0 : ∀ (U : Type), Finite U → Nat.card (U ⊕ Fin (OfNat.ofNat (nat_lit 3))) = Nat.card U + Nat.cast (nat_lit 3) from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                   have q20 := fun (q1 : ShelfModel.Stage) => have q18 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.tr_fact (IsHFinite U) _
                                                     (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q17 := (fun (q5 : Reidx q1)
                                                     (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Aug U) _ (fun i => q2 (q5.run i) ⊕ Fin 3)
                                                     (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty q5.stage)
                                                     (@Rep.reidx q1 _ _ U q2 q3 q5))) :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (Aug U)) _ q7 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                     (GermKit.U.standard Type) _ U _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q11 := (Transfer.Prog.rep_read _ _ _ _ _
                                                     (hcard._proof_1 U) _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard U) _ (fun i => Nat.card (q2 (q5.run i)))
                                                     (@Transfer.Prog.models_empty q5.stage) q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 3 _ (fun i => Nat.cast 3) q12 (@Transfer.tr_std q5.stage ℕ
                                                     (Nat.cast 3)) :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hcard U) 3) _ q13 :); have q16 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (hcard
                                                     (Aug U)) _ _ _ q8 q14) (fun (q15 : ShelfModel.Sample) => q0 _ (q6 q15)) :); (Transfer.doneBase q5.stage _ q16 :) :); (Transfer.dischargeProof _ _ _ hu _ q4 q17 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q18 :)
                                                   exact Transfer.doneClose _ _ q20); rename_i qc0; clear U qc0 l small hu; intro U hu); simp
    exact ⟨by (suffices q0 : ∀ (U : Type), Finite U → Finite (U ⊕ Fin 3) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q4 := (Transfer.tr_fact (IsHFinite U) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ U _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q11 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) =>
                    have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Aug U) _ (fun i => q2 (q5.run i) ⊕ Fin 3) (@Transfer.Prog.models_empty q5.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                    (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ U _ _ (@Transfer.Prog.models_empty q5.stage) (@Rep.reidx q1 _ _ U q2 q3 q5))) :); have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q7 :);
                    have q10 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (Aug U)) _ q8) (fun (q9 : ShelfModel.Sample) => q0 _ (q6 q9)) :); (Transfer.doneBase q5.stage _ q10 :) :); (Transfer.dischargeProof _ _ _ hu _ q4 q11 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q12 :)
                  exact Transfer.doneClose _ _ q14); rename_i qc0; clear U qc0 l small hu c; intro U hu); infer_instance,by
                                                     rw [c]; push_cast; (set_option backward.isDefEq.respectTransparency false in
                                                                         rename_i qi1
                                                                         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                                                         let q3 : (Hy ℝ) := hnatCast (hcard U) + 3
                                                                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                         let q7 := Q 509999900
                                                                         have q9 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q7) (@And.left _ _
                                                                           (@Q_large _)) (Tropic.Step.of_zero q6 q7 true q4)
                                                                         let q10 := Tropic.Step.one q6
                                                                         have q11 := Tropic.Step.cmp_link q6 (Scale.v locTier) q7 q10 (@And.right _ _ (@QS_cmp _)) q9
                                                                         let q13 := Tropic.Step.two q6
                                                                         have q14 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U))
                                                                           fun h => 3) }) 3 3 13 rfl rfl
                                                                         have q15 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U))
                                                                           fun h => 3) }) 0 q10 13 rfl rfl
                                                                         have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Tropic.Op.castRow q6 3)
                                                                         have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 2 _ 13 rfl rfl) _ _ q14 q3 _ (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) rfl)
                                                                         have q18 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
                                                                         have q23 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U))
                                                                           fun h => 3) }) 2 (hnatCast (hcard U)) 13 rfl rfl
                                                                         have q30 := Tropic.spot_intro q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U))
                                                                           fun h => 3) }) 1 q3 13 rfl rfl
                                                                         have q31 := Tropic.checked q6 ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U))
                                                                           fun h => 3) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) 13 rfl rfl
                                                                         have q33 := fun (q1 : ¬Scale.Mod locTier q3) => have q21 := (fun (q19 : Tropic.Cmp q6 q13 q3 q10) => Tropic.Mag.finish _ _
                                                                           (@Tropic.Mag.forceOut q6 _ _ _ q10 _ q15 q3 _ (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) q1 q11 _ (@Tropic.Mag.weak q6 _ _ q13 q3 _
                                                                           (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) q10 _ q15 q19 (@Tropic.Step.cmp_z q6 _ q3 q10 q1) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 _ _ 13 rfl rfl)) :);
                                                                           have q22 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q15 q21) 3 :); have q26 := (fun
                                                                           (q12 : ¬Tropic.Cmp q6 q13 q3 (hnatCast (hcard U))) => have q24 := (Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 13 2))
                                                                           (Tropic.Lin.ofSmall _ _ false _ false _ _ q23 q12) :); (Tropic.Lin.finish q6
                                                                           ({ base := 13, env := Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q10) fun h => q3) (Tropic.fork q6 2 (fun h => hnatCast (hcard U)) fun h => 3) }) false q3 false
                                                                           (Tropic.Pack.spot (Nat.pow 13 1)) (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.spot (Nat.pow 13 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 3))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 3) (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Lin.plus _ _ _ _ _ q18 _ q24) 0
                                                                           (@Tropic.checked q6 _ _ 13 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v locTier) q3 q10 q1) :) :); have q27 := (Tropic.Step.cmp_link _ _ _ _
                                                                           (Classical.byContradiction q26) (Tropic.Step.cmp_z q6 (Scale.v locTier) q3 q10 q1) :); have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q23 _ _ q15
                                                                           (@Scale.small_mod _ _ qi1) q27 (Tropic.Mag.rootMark q6 (Scale.v locTier)) :); have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.weak q6 _ _ q13 q3 _
                                                                           (@Tropic.spot_intro q6 _ 1 q3 13 rfl rfl) _ _ q23 (Classical.byContradiction q26) (Tropic.Step.cmp_z q6 (Scale.v locTier) q3 q10 q1) (@Tropic.Mag.twoMark q6 _)) :);
                                                                           have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ q15 _ _ q30 q1 q11 _ q29 q31 :); (Tropic.Mag.finish _ _ q32 :)
                                                                         exact Classical.byContradiction q33)⟩
  obtain ⟨w,p,c,d⟩ : ∃ (w : Grid U Solo (Aug U) Reed Reed) (p : Pier (Aug U)),
      HFinset.card (on w) = 1 ∧ ∀ k i, site w k i ∉ pair p := by
    (suffices q0 : ∀ (x7 : Type), ∀ (capture : ℕ), ∀ (x9 : ℕ), ∀ (x10 : ℕ), @Exists (Geo x7 Unit (x7 ⊕ Fin 3) ((Fin capture × Fin x9) × Fin x10) ((Fin capture × Fin x9) × Fin x10)) (fun (w : Geo x7 Unit (x7 ⊕ Fin 3)
       ((Fin capture × Fin x9) × Fin x10) ((Fin capture × Fin x9) × Fin x10)) => @Exists (Ports (x7 ⊕ Fin 3)) (fun (p : Ports (x7 ⊕ Fin 3)) => @And (@Eq ℕ (Finset.card w.c) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))
       (∀ (k : Unit), ∀ (i : x7), @Not (@Membership.mem (x7 ⊕ Fin 3) (Finset (x7 ⊕ Fin 3)) _ (@insert (x7 ⊕ Fin 3) (Finset (x7 ⊕ Fin 3)) (@Finset.instInsert (x7 ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) p.a ({p.b}))
       (DFunLike.coe w.s (k, i)))))) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q31 := Grid U Solo (Aug U) Reed Reed
        have q123 := fun (q1 : ShelfModel.Stage) => have q121 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Solo _ (fun i => Unit) q11 (@Transfer.tr_std q1 Type Unit) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ Fin 3) _ _ q11 :);
          have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 i ⊕ Fin 3) q12 q13 :); have q119 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 chunks q5) => have q15 := (Transfer.Prog.models_push _
          (fun ρ => ℕ) (fixed ℕ) _ chunks _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _
          (fun i => Fin (q5 i)) (@Transfer.Prog.models_empty q1) q16 :); have q117 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 height q7) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q7
          (@Transfer.Prog.models_empty q1) q8 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q7 i)) q17 q19 :);
          have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q5 i) × Fin (q7 i)) (@Transfer.Prog.models_empty q1) q21 :);
          have q115 := (fun (q9 : ShelfModel.Sample → ℕ) (q10 : Rep q1 extent q9) => have q23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q9 (@Transfer.Prog.models_empty q1) q10 :);
          have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q9 i)) q22 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q5 i) × Fin (q7 i)) × Fin (q9 i)) q14 q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _
          (fun i => (Fin (q5 i) × Fin (q7 i)) × Fin (q9 i)) q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q28 :); have q110 := (fun (q30 : NSA.Obj.El q31) (q32 : Reidx q1)
          (q33 : (i : ShelfModel.Sample) → Geo (q2 (q32.run i)) Unit (q2 (q32.run i) ⊕ Fin 3) ((Fin (q5 (q32.run i)) × Fin (q7 (q32.run i))) × Fin (q9 (q32.run i))) ((Fin (q5 (q32.run i)) × Fin (q7 (q32.run i))) × Fin (q9 (q32.run i))))
          (q34 : Rep q32.stage q30 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q32.run i) ⊕ Fin 3) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q32.stage) (@Rep.reidx q1 q4 _ U q2 q3 q32))) :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Ports ρ.2) _ _ q35 :); have q108 := (fun
          (q37 : NSA.Obj.El (Pier (Aug U))) (q38 : Reidx q32.stage) (q39 : (i : ShelfModel.Sample) → Ports (q2 (q32.run (q38.run i)) ⊕ Fin 3)) (q40 : Rep q38.stage q37 q39) => have q41 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ Solo _ (fun i => Unit) (@Transfer.Prog.models_empty q38.stage) (@Transfer.tr_std q38.stage Type Unit) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q32.run (q38.run i)))
          (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q3 q32) q38) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Solo _ (fun i => Unit) q42 (@Transfer.tr_std q38.stage Type Unit) :);
          have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q32.run (q38.run i)) ⊕ Fin 3) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q42) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ chunks _ (fun i => q5 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q6 q32) q38) :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q45 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q5 (q32.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q46 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ height _ (fun i => q7 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q8 q32) q38) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q48 :);
          have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q7 (q32.run (q38.run i)))) q47 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :);
          have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q5 (q32.run (q38.run i))) × Fin (q7 (q32.run (q38.run i)))) (@Transfer.Prog.models_empty q38.stage) q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q9 (q32.run (q38.run i))) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx (Rep.reidx q10 q32) q38) :);
          have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q9 (q32.run (q38.run i)))) q52 q54 :);
          have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q5 (q32.run (q38.run i))) × Fin (q7 (q32.run (q38.run i)))) × Fin
          (q9 (q32.run (q38.run i)))) q44 q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q5 (q32.run (q38.run i))) × Fin (q7 (q32.run (q38.run i)))) × Fin (q9 (q32.run (q38.run i)))) q57 q56 :);
          have q59 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q31 _ q30 _ (fun i => q33 (q38.run i)) q58 (@Rep.reidx _ q31 _ q30 q33 q34 q38) :); have q60 := (Transfer.Prog.rep_read _ _ _ _ _
          (@on._proof_1 U Solo (Aug U) Reed Reed q30) _ q59 :); have q61 := (@Transfer.Prog.models_push q38.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Solo) (Transfer.Prog.push PUnit.{1} (fun ρ =>
          Type) q4 Transfer.Prog.empty Solo) (on q30) (fun i => ⟨PUnit.unit, Unit⟩) (fun i => (q33 (q38.run i)).c) q41 q60 :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Solo (on q30)) _ q61 :);
          have q63 := (Transfer.tr_eq _ _ (HFinset.card (on q30)) _ _ _ q62 (@Transfer.tr_std q38.stage ℕ 1) :); have q106 := (fun (q64 : NSA.Obj.El Solo) (q65 : Reidx q38.stage) (q66 : ShelfModel.Sample → Unit)
          (q67 : Rep q65.stage q64 q66) => have q92 := (Rep.reidx (Rep.reidx (Rep.reidx q10 q32) q38) q65 :); have q104 := (fun (q68 : NSA.Obj.El U) (q69 : Reidx q65.stage) (q70 : (i : ShelfModel.Sample) → q2 (q32.run (q38.run (q65.run
          (q69.run i))))) (q71 : Rep q69.stage q68 q70) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) (@Transfer.Prog.models_empty q69.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ q4 _ U _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q32) q38) q65) q69))) :);
          have q73 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 (Aug U) q37) _ (@Transfer.Prog.models_push _ _ _ _ _ q37 _ _ q72 (@Rep.reidx _ _ _ q37 _ (@Rep.reidx _ _ _ q37 q39 q40 q65) q69)) :);
          have q74 := (@Transfer.Prog.models_push q69.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Aug U)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Aug U)) (pair q37) (fun i => ⟨PUnit.unit, q2
          (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3⟩) (fun (i : ShelfModel.Sample) => @insert (q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) (Finset (q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3)) (@Finset.instInsert
          (q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) ((q39 (q65.run (q69.run i))).a) ({(q39 (q65.run (q69.run i))).b})) q72 q73 :); have q75 := (@site._proof_1 U Solo
          (Aug U) Reed Reed q30 q64 q68 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Solo _ (fun i => Unit) (@Transfer.Prog.models_empty q69.stage) (@Transfer.tr_std q69.stage Type Unit) :); have q77 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q32) q38) q65) q69 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q32.run (q38.run (q65.run (q69.run i))))) q76 q77 :);
          have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q32.run (q38.run (q65.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) q77 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.2 ⊕ Fin 3) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) q78 q80 :); have q82 := (Rep.reidx (Rep.reidx (Rep.reidx
          (Rep.reidx q6 q32) q38) q65) q69 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ (fun i => q5 (q32.run (q38.run (q65.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) q82 :);
          have q84 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q5 (q32.run (q38.run (q65.run (q69.run i))))))
          (@Transfer.Prog.models_empty q69.stage) q84 :); have q86 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q8 q32) q38) q65) q69 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q7 (q32.run
          (q38.run (q65.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) q86 :); have q88 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q87 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _
          (fun i => Fin (q7 (q32.run (q38.run (q65.run (q69.run i)))))) q85 q88 :); have q90 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i =>
          Fin (q5 (q32.run (q38.run (q65.run (q69.run i))))) × Fin (q7 (q32.run (q38.run (q65.run (q69.run i)))))) (@Transfer.Prog.models_empty q69.stage) q90 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _
          (fun i => q9 (q32.run (q38.run (q65.run (q69.run i))))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx q92 q69) :); have q94 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q93 :);
          have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q9 (q32.run (q38.run (q65.run (q69.run i)))))) q91 q94 :); have q96 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q95 :);
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q5 (q32.run (q38.run (q65.run (q69.run i))))) × Fin (q7 (q32.run (q38.run (q65.run (q69.run i)))))) × Fin (q9 (q32.run (q38.run (q65.run
          (q69.run i)))))) q81 q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q5 (q32.run (q38.run (q65.run (q69.run i))))) × Fin (q7 (q32.run (q38.run (q65.run (q69.run i)))))) × Fin (q9
          (q32.run (q38.run (q65.run (q69.run i)))))) q97 q96 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.2 ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) q31 _ q30 _ (fun i => q33 (q38.run (q65.run (q69.run i)))) q98
          (@Rep.reidx _ q31 _ q30 _ (@Rep.reidx _ q31 _ q30 _ (@Rep.reidx _ q31 _ q30 q33 q34 q38) q65) q69) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2) Solo _ q64 _ (fun i => q66 (q69.run i)) q99
          (Rep.reidx q67 q69) :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.1.1.2) U _ q68 _ q70 q100 q71 :); have q102 := (@Transfer.Prog.models_push q69.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2)
          (Aug U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset (Aug U)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Aug U)) (pair q37)) (site q30 q64 q68) (fun
          (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (⟨PUnit.unit, q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3⟩) (@insert (q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) (Finset (q2
          (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3)) (@Finset.instInsert (q2 (q32.run (q38.run (q65.run (q69.run i)))) ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) ((q39 (q65.run (q69.run i))).a)
          ({(q39 (q65.run (q69.run i))).b}))) (fun i => DFunLike.coe (q33 (q38.run (q65.run (q69.run i)))).s (q66 (q69.run i), q70 i)) q74 (Transfer.Prog.rep_read _ _ _ _ _ q75 _ q101) :); have q103 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q102 :); (Transfer.tr_not _ _ q103 :) :); (@Transfer.tr_all q65.stage U (fun i => q2 (q32.run (q38.run (q65.run i)))) (fun i => site q30 q64 i ∉ pair q37) (fun (i : ShelfModel.Sample) => fun (x78 : q2 (q32.run
          (q38.run (q65.run i)))) => @Not (@Membership.mem (q2 (q32.run (q38.run (q65.run i))) ⊕ Fin 3) (Finset (q2 (q32.run (q38.run (q65.run i))) ⊕ Fin 3)) _ (@insert (q2 (q32.run (q38.run (q65.run i))) ⊕ Fin 3) (Finset (q2 (q32.run
          (q38.run (q65.run i))) ⊕ Fin 3)) (@Finset.instInsert (q2 (q32.run (q38.run (q65.run i))) ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) ((q39 (q65.run i)).a) ({(q39 (q65.run i)).b})) (DFunLike.coe (q33 (q38.run
          (q65.run i))).s (q66 i, x78)))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q32) q38) q65) q104 :) :); have q107 := (Transfer.tr_all Solo _ (fun k => ∀ (i : NSA.Obj.El U), site q30 k i ∉ pair q37) (fun (i : ShelfModel.Sample) => fun
          (k : Unit) => ∀ (x74 : q2 (q32.run (q38.run i))), @Not (@Membership.mem (q2 (q32.run (q38.run i)) ⊕ Fin 3) (Finset (q2 (q32.run (q38.run i)) ⊕ Fin 3)) _ (@insert (q2 (q32.run (q38.run i)) ⊕ Fin 3) (Finset (q2 (q32.run
          (q38.run i)) ⊕ Fin 3)) (@Finset.instInsert (q2 (q32.run (q38.run i)) ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) ((q39 i).a) ({(q39 i).b})) (DFunLike.coe (q33 (q38.run i)).s (k, x74))))
          (@Transfer.tr_std q38.stage Type Unit) q106 :); (Transfer.tr_and _ _ _ _ q63 q107 :) :); (Transfer.tr_ex (Pier (Aug U)) _ (fun p => HFinset.card (on q30) = 1 ∧ ∀ (k : NSA.Obj.El Solo) (i : NSA.Obj.El U), site q30 k i ∉ pair p)
          (fun (i : ShelfModel.Sample) => fun (p : Ports (q2 (q32.run i) ⊕ Fin 3)) => @And (Finset.card (q33 i).c = 1) (∀ (k : Unit), ∀ (x48 : q2 (q32.run i)), @Not (@Membership.mem (q2 (q32.run i) ⊕ Fin 3) (Finset (q2
          (q32.run i) ⊕ Fin 3)) _ (@insert (q2 (q32.run i) ⊕ Fin 3) (Finset (q2 (q32.run i) ⊕ Fin 3)) (@Finset.instInsert (q2 (q32.run i) ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) p.a ({p.b})) (DFunLike.coe (q33 i).s
          (k, x48))))) q36 q108 :) :); have q111 := (@Transfer.tr_ex q1 q31 (fun i => Geo (q2 i) Unit (q2 i ⊕ Fin 3) ((Fin (q5 i) × Fin (q7 i)) × Fin (q9 i)) ((Fin (q5 i) × Fin (q7 i)) × Fin (q9 i))) (fun w => ∃ p, HFinset.card
          (on w) = 1 ∧ ∀ (k : NSA.Obj.El Solo) (i : NSA.Obj.El U), site w k i ∉ pair p) (fun (i : ShelfModel.Sample) => fun (w : Geo (q2 i) Unit (q2 i ⊕ Fin 3) ((Fin (q5 i) × Fin (q7 i)) × Fin (q9 i)) ((Fin (q5 i) × Fin (q7 i)) × Fin
          (q9 i))) => @Exists (Ports (q2 i ⊕ Fin 3)) (fun (p : Ports (q2 i ⊕ Fin 3)) => @And (Finset.card w.c = 1) (∀ (k : Unit), ∀ (x43 : q2 i), @Not (@Membership.mem (q2 i ⊕ Fin 3) (Finset (q2 i ⊕ Fin 3)) _ (@insert (q2 i ⊕ Fin 3) (Finset
          (q2 i ⊕ Fin 3)) (@Finset.instInsert (q2 i ⊕ Fin 3) (fun a b => Classical.propDecidable (a = b))) p.a ({p.b})) (DFunLike.coe w.s (k, x43)))))) q29 q110 :); have q113 := (fun (q112 : ShelfModel.Sample) => q0 (q2 q112) (q5 q112)
          (q7 q112) (q9 q112) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q111 q113) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q1 Type ℕ) q117 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q119 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q121 :)
        exact Transfer.doneClose _ _ q123); rename_i qc0; clear U qc0 l small hu ma; intro U capture capture capture)
    let s : Unit × U ↪ U ⊕ Fin 3 := ⟨fun t => .inl t.2,by rintro ⟨⟨⟩,i⟩ ⟨⟨⟩,j⟩; simp⟩
    refine ⟨⟨s,{()},Equiv.prodPUnit _⟩,
      ⟨.inr 0,.inr 1,.inr 2,by simp,by simp,by simp⟩,by simp,by simp [s]⟩
  obtain ⟨f,t,k,h⟩ : ∃ f : Menu (Aug U), HFinset.card f ≤ HFinset.card l + 1 ∧
      braid p ∈ f ∧ ∀ g, g ∈ l → push w g ∈ f := by
    (suffices q0 : ∀ (x11 : Type), ∀ (x12 : Finset ((x11 → Bool) ≃ (x11 → Bool))), ∀ (x13 : Ports (x11 ⊕ Fin 3)), ∀ (capture : ℕ), ∀ (x15 : ℕ), ∀ (x16 : ℕ), ∀ (x17 : Geo x11 Unit (x11 ⊕ Fin 3) ((Fin capture × Fin x15) × Fin x16)
       ((Fin capture × Fin x15) × Fin x16)), @Exists (Finset ((x11 ⊕ Fin 3 → Bool) ≃ (x11 ⊕ Fin 3 → Bool))) (fun (f : Finset ((x11 ⊕ Fin 3 → Bool) ≃ (x11 ⊕ Fin 3 → Bool))) => @And (@LE.le ℕ _ (Finset.card f) (@HAdd.hAdd ℕ ℕ ℕ _
       (Finset.card x12) (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) (Ports.braid x13 ∈ f ∧ ∀ g ∈ x12, Wire.push x17.s x17.c g ∈ f)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q11 := HPerm (Packet U)
        let q53 := Packet (Aug U)
        let q57 := HPerm q53
        have q77 := @instAddHy._proof_1 ℕ instAddNat (HFinset.card l) 1
        have q163 := fun (q1 : ShelfModel.Stage) => have q161 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q6 :);
          have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i =>
          q2 i → Bool) q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => (q2 i → Bool) ≃ (q2 i → Bool))
          (@Transfer.Prog.models_empty q1) q10 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q12 :); have q160 := (fun (q14 : Reidx q1) (q15 : (i : ShelfModel.Sample) → Finset ((q2 (q14.run i) → Bool) ≃ (q2
          (q14.run i) → Bool))) (q16 : Rep q14.stage l q15) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q14.run i) ⊕ Fin 3) (@Transfer.Prog.models_empty q14.stage)
          (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q14.stage) (@Rep.reidx q1 q4 _ U q2 q3 q14))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Ports ρ.2) _ _ q17 :); have q158 := (fun (q19 : Reidx q14.stage) (q20 : (i : ShelfModel.Sample) → Ports (q2 (q14.run (q19.run i)) ⊕ Fin 3)) => let q22 := (q19.stage :); fun (q21 : Rep q22 p q20) =>
          have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q14.run (q19.run i))) (@Transfer.Prog.models_empty q22) (Rep.reidx (Rep.reidx q3 q14) q19) :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q4 _ Solo _ (fun i => Unit) q29 (@Transfer.tr_std q22 Type Unit) :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q14.run (q19.run i)) ⊕ Fin 3) q30
          (@Transfer.Prog.rep_readType q22 _ _ _ _ q29) :); have q156 := (fun (q23 : ShelfModel.Sample → ℕ) (q24 : Rep q22 chunks q23) => have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ chunks _ q23
          (@Transfer.Prog.models_empty q22) q24 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q23 i))
          (@Transfer.Prog.models_empty q22) q33 :); have q154 := (fun (q25 : ShelfModel.Sample → ℕ) (q26 : Rep q22 height q25) => have q35 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ q25
          (@Transfer.Prog.models_empty q22) q26 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q35 :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q25 i)) q34 q36 :);
          have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q23 i) × Fin (q25 i)) (@Transfer.Prog.models_empty q22) q38 :);
          have q152 := (fun (q27 : ShelfModel.Sample → ℕ) (q28 : Rep q22 extent q27) => have q40 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ q27 (@Transfer.Prog.models_empty q22) q28 :);
          have q41 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _ (fun i => Fin (q27 i)) q39 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 × ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q23 i) × Fin (q25 i)) × Fin (q27 i)) q31 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _
          (fun i => (Fin (q23 i) × Fin (q25 i)) × Fin (q27 i)) q44 q43 :); have q46 := (Transfer.Prog.rep_readType _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q45 :); have q150 := (fun (q47 : Reidx q22)
          (q48 : (i : ShelfModel.Sample) → Geo (q2 (q14.run (q19.run (q47.run i)))) Unit (q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3) ((Fin (q23 (q47.run i)) × Fin (q25 (q47.run i))) × Fin (q27 (q47.run i))) ((Fin (q23 (q47.run i)) × Fin
          (q25 (q47.run i))) × Fin (q27 (q47.run i)))) (q49 : Rep q47.stage w q48) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3)
          (@Transfer.Prog.models_empty q47.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ U _ _ (@Transfer.Prog.models_empty q47.stage) (@Rep.reidx q22 q4 _ U _ (Rep.reidx
          (Rep.reidx q3 q14) q19) q47))) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q50 (@Transfer.tr_std q47.stage Type Bool) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q51 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool) (@Transfer.Prog.models_empty q47.stage) q52 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool) q54 q52 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q55 :);
          have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => (q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool))
          (@Transfer.Prog.models_empty q47.stage) q56 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q58 :); have q143 := (fun (q60 : NSA.Obj.El (Menu (Aug U))) (q61 : Reidx q47.stage)
          (q62 : (i : ShelfModel.Sample) → Finset ((q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool))) (q63 : Rep q61.stage q60 q62) => have q64 := (Rep.reidx
          (Rep.reidx (Rep.reidx (Rep.reidx q3 q14) q19) q47) q61 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q64 :);
          have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2 ⊕ Fin 3) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3)
          (@Transfer.Prog.models_empty q61.stage) q66 :); have q68 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q67 (@Transfer.tr_std q61.stage Type Bool) :); have q69 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool) (@Transfer.Prog.models_empty q61.stage) q69 :);
          have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool) q70 q69 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q71 :);
          have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => (q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool))
          (@Transfer.Prog.models_empty q61.stage) q72 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q57) _ q60 _ q62 q73 q63 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
          (@HFinset.card._proof_1 q57 q60) _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card q60) _ (fun i => Finset.card (q62 i)) (@Transfer.Prog.models_empty q61.stage) q75 :);
          have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i)))) → Bool) (@Transfer.Prog.models_empty q61.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ q65 (@Transfer.tr_std q61.stage Type Bool))) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q65 (@Transfer.tr_std q61.stage Type Bool) :);
          have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run i)))) → Bool) q78 q80 :);
          have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => (q2 (q14.run (q19.run (q47.run (q61.run i)))) → Bool) ≃ (q2 (q14.run
          (q19.run (q47.run (q61.run i)))) → Bool)) (@Transfer.Prog.models_empty q61.stage) q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q11) _ l _ (fun i => q15 (q19.run (q47.run (q61.run i)))) q83
          (@Rep.reidx _ _ _ l _ (@Rep.reidx q22 _ _ l _ (@Rep.reidx _ _ _ l q15 q16 q19) q47) q61) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 q11 l) _ q84 :); have q86 := (Transfer.Prog.models_push _ (fun ρ =>
          ℕ) (fixed ℕ) _ (HFinset.card l) _ (fun i => Finset.card (q15 (q19.run (q47.run (q61.run i))))) (@Transfer.Prog.models_empty q61.stage) q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q86
          (@Transfer.tr_std q61.stage ℕ 1) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card l + 1) _ (fun i => Finset.card (q15 (q19.run (q47.run (q61.run i)))) + 1) q76
          (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q87) :); have q89 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@braid._proof_1 (Aug U) p) _
          (@Transfer.Prog.models_push _ _ _ _ _ p _ _ q67 (@Rep.reidx _ _ _ p _ (@Rep.reidx q22 _ _ p q20 q21 q47) q61)) :); have q91 := (@Transfer.Prog.models_push q61.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q57
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q57) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57) q60) (braid p) (fun i => ⟨⟨PUnit.unit, (q2 (q14.run (q19.run (q47.run
          (q61.run i)))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run i)))) ⊕ Fin 3 → Bool)⟩, q62 i⟩) (fun i => Ports.braid (q20 (q47.run (q61.run i)))) q74 q90 :); have q92 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.2 ∈ ρ.1.2) _ _ q91 :); have q140 := (fun (q93 : NSA.Obj.El q11) (q94 : Reidx q61.stage) (q95 : (i : ShelfModel.Sample) → (q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run
          (q94.run i))))) → Bool)) (q96 : Rep q94.stage q93 q95) => have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run (q94.run i)))))) (@Transfer.Prog.models_empty q94.stage)
          (@Rep.reidx _ q4 _ U _ q64 q94) :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q97 (@Transfer.tr_std q94.stage Type Bool) :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 → ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) → Bool) (@Transfer.Prog.models_empty q94.stage) q99 :);
          have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet U) _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) → Bool) q100 q99 :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ =>
          ρ.1.2 ≃ ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q11 _ (fun i => (q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run
          (q94.run i))))) → Bool)) (@Transfer.Prog.models_empty q94.stage) q102 :); have q104 := (Rep.reidx (@Rep.reidx _ _ _ l _ (@Rep.reidx q22 _ _ l _ (@Rep.reidx _ _ _ l q15 q16 q19) q47) q61) q94 :);
          have q105 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q11) _ l _ (fun i => q15 (q19.run (q47.run (q61.run (q94.run i))))) q103 q104 :); have q106 := (Transfer.Prog.models_push _ (fun ρ =>
          ρ.1.2) q11 _ q93 _ q95 q105 q96 :); have q107 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i => q2 (q14.run (q19.run (q47.run
          (q61.run (q94.run i))))) ⊕ Fin 3) (@Transfer.Prog.models_empty q94.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ q97) :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q108
          (@Transfer.tr_std q94.stage Type Bool) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run
          (q61.run (q94.run i))))) ⊕ Fin 3 → Bool) (@Transfer.Prog.models_empty q94.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q53 _ (fun i => q2 (q14.run (q19.run (q47.run (q61.run
          (q94.run i))))) ⊕ Fin 3 → Bool) q111 q110 :); have q113 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q57 _ (fun i => (q2 (q14.run (q19.run
          (q47.run (q61.run (q94.run i))))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) ⊕ Fin 3 → Bool)) (@Transfer.Prog.models_empty q94.stage) q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ =>
          Finset ρ.2) (HFinset q57) _ q60 _ (fun i => q62 (q94.run i)) q114 (@Rep.reidx _ _ _ q60 q62 q63 q94) :); have q116 := (Rep.reidx (Rep.reidx (Rep.reidx q24 q47) q61) q94 :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
          (fixed ℕ) _ chunks _ (fun i => q23 (q47.run (q61.run (q94.run i)))) (@Transfer.Prog.models_empty q94.stage) q116 :); have q118 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q117 :);
          have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Current.Piece _ (fun i => Fin (q23 (q47.run (q61.run (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) q118 :); have q120 := (Rep.reidx (Rep.reidx
          (Rep.reidx q26 q47) q61) q94 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ height _ (fun i => q25 (q47.run (q61.run (q94.run i)))) (@Transfer.Prog.models_empty q94.stage) q120 :);
          have q122 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q121 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Depth _ (fun i => Fin (q25 (q47.run (q61.run (q94.run i))))) q119 q122 :);
          have q124 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Row _ (fun i => Fin (q23 (q47.run (q61.run (q94.run i)))) × Fin (q25 (q47.run (q61.run
          (q94.run i))))) (@Transfer.Prog.models_empty q94.stage) q124 :); have q126 := (Rep.reidx (Rep.reidx (Rep.reidx q28 q47) q61) q94 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ extent _ (fun i => q27
          (q47.run (q61.run (q94.run i)))) (@Transfer.Prog.models_empty q94.stage) q126 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Sheet _
          (fun i => Fin (q27 (q47.run (q61.run (q94.run i))))) q125 q128 :); have q130 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q129 :); have q131 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Aug U) _ (fun i =>
          q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) ⊕ Fin 3) q97 (@Transfer.Prog.rep_readType _ _ _ _ _ q97) :); have q132 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Solo _ (fun i => Unit) q131
          (@Transfer.tr_std q94.stage Type Unit) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q23 (q47.run (q61.run (q94.run i)))) × Fin (q25 (q47.run (q61.run (q94.run i))))) × Fin (q27 (q47.run
          (q61.run (q94.run i))))) q132 q130 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Reed _ (fun i => (Fin (q23 (q47.run (q61.run (q94.run i)))) × Fin (q25 (q47.run (q61.run (q94.run i))))) × Fin (q27 (q47.run
          (q61.run (q94.run i))))) q133 q130 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Geo ρ.1.1.1.1.2 ρ.1.1.2 ρ.1.1.1.2 ρ.1.2 ρ.2) (Grid U Solo (Aug U) Reed Reed) _ w _ (fun i => q48 (q61.run (q94.run i))) q134
          (@Rep.reidx _ _ _ w _ (@Rep.reidx _ _ _ w q48 q49 q61) q94) :); have q136 := (Transfer.Prog.models_push _ (fun ρ => (ρ.1.1.1.1.1.2 → Bool) ≃ (ρ.1.1.1.1.1.2 → Bool)) q11 _ q93 _ q95 q135 q96 :);
          have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@push._proof_1 U Solo (Aug U) Reed Reed w q93) _ q136 :); have q138 := (@Transfer.Prog.models_push q94.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q57
          (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q57) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q57) q60) (push w q93) (fun i => ⟨⟨PUnit.unit, (q2 (q14.run (q19.run (q47.run
          (q61.run (q94.run i))))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run (q61.run (q94.run i))))) ⊕ Fin 3 → Bool)⟩, q62 (q94.run i)⟩) (fun i => Wire.push (q48 (q61.run (q94.run i))).s (q48 (q61.run (q94.run i))).c
          (q95 i)) q115 q137 :); have q139 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q138 :); (Transfer.tr_arrow _ _ _ _ q107 q139 :) :); have q141 := (Transfer.tr_all q11 _ (fun g => g ∈ l → push w g ∈ q60) (fun i g =>
          g ∈ q15 (q19.run (q47.run (q61.run i))) → Wire.push (q48 (q61.run i)).s (q48 (q61.run i)).c g ∈ q62 i) q82 q140 :); (Transfer.tr_and _ _ _ _ q89 (Transfer.tr_and _ _ _ _ q92 q141) :) :); have q144 := (@Transfer.tr_ex q47.stage
          (Menu (Aug U)) (fun i => Finset ((q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool) ≃ (q2 (q14.run (q19.run (q47.run i))) ⊕ Fin 3 → Bool))) (fun f => HFinset.card f ≤ HFinset.card l + 1 ∧ braid p ∈ f ∧ ∀ g ∈ l, push w g ∈ f)
          (fun i f => Finset.card f ≤ Finset.card (q15 (q19.run (q47.run i))) + 1 ∧ Ports.braid (q20 (q47.run i)) ∈ f ∧ ∀ g ∈ q15 (q19.run (q47.run i)), Wire.push (q48 i).s (q48 i).c g ∈ f) q59 q143 :);
          have q148 : (∀ (q145 : ShelfModel.Sample), ∃ f, Finset.card f ≤ Finset.card (q15 (q19.run (q47.run q145))) + 1 ∧ Ports.braid (q20 (q47.run q145)) ∈ f ∧ ∀ g ∈ q15 (q19.run (q47.run q145)), Wire.push (q48 q145).s
            (q48 q145).c g ∈ f) := (fun (q145 : ShelfModel.Sample) => let q146 := (q47.run q145 :); (q0 (q2 (q14.run (q19.run q146))) (q15 (q19.run q146)) (q20 q146) (q23 q146) (q25 q146) (q27 q146) (q48 q145) :) :);
          (Transfer.doneBase q47.stage _ (Transfer.finish _ _ q144 q148) :) :); (Transfer.discharge _ _ (Grid U Solo (Aug U) Reed Reed) _ _ q46 q150 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q152 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q154 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22 Type ℕ) q156 :) :); (@Transfer.discharge.{0} q14.stage (Transfer.charge (Transfer.charge
          (Transfer.charge ShelfModel.Stage.first (fixed ℕ) extent) (fixed ℕ) height) (fixed ℕ) chunks) (∃ f, HFinset.card f ≤ HFinset.card l + 1 ∧ braid p ∈ f ∧ ∀ g ∈ l, push w g ∈ f) (Pier (Aug U)) p (fun i => Ports (q2
          (q14.run i) ⊕ Fin 3)) q18 q158 :) :); (Transfer.discharge _ _ (Menu U) _ _ q13 q160 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q161 :)
        exact Transfer.doneClose _ _ q163); rename_i qc0; clear U qc0 l small hu ma w p c d; intro U l p capture capture capture w)
    classical
    exact ⟨insert p.braid (l.image _), (Finset.card_insert_le ..).trans
      (Nat.add_le_add_right Finset.card_image_le _),
      Finset.mem_insert_self .., fun _ m =>
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem (Wire.push w.s w.c) m)⟩
  refine ⟨_,ma,w,p,f,by simp [card,c],?_,by (set_option backward.isDefEq.respectTransparency false in
                                             let q2 : (Hy ℝ) := hnatCast (HFinset.card f)
                                             have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                             let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                             let q6 := Q 509999900
                                             have q8 := fun (q3 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                               (Tropic.Step.of_zero q5 q6 true q3)
                                             let q9 := Tropic.Step.one q5
                                             have q10 := Tropic.Step.cmp_link q5 (Scale.v locTier) q6 q9 (@And.right _ _ (@QS_cmp _)) q8
                                             let q11 : (Hy ℝ) := hnatCast (HFinset.card l)
                                             have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }) 0 q9 7 rfl rfl
                                             have q13 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }) 1 q6 7 rfl rfl
                                             let q14 := Tropic.Step.two q5
                                             have q15 := @Iff.mp _ (¬Tropic.Cmp q5 q14 q6 q9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                             have q16 := Tropic.Mag.weak _ _ _ _ _ _ q13 _ _ q12 (@And.right _ _ (@QS_cmp _)) q8 (@Tropic.Mag.rightMark q5 _ q14 _ (@Tropic.Mag.rootMark q5 _))
                                             have q17 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 7 1))))) 7 rfl rfl
                                             have q18 := Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q13 q15 q10 _ q16 q17
                                             have q21 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }) 2 q2 7 rfl rfl
                                             have q22 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 q14 (Scale.v locTier))
                                             have q24 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q9) fun h => q6) (Tropic.fork q5 2 (fun h => q2) fun h => q11) }) (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 7 2))))) 7 rfl rfl
                                             have q29 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                             have q30 := Tropic.Op.subRow q5 q2 (hnatCast (HFinset.card l + 1))
                                             let q31 : (Hy ℝ) := hnatCast 1
                                             have q32 := Tropic.Op.aliasEq q5 q31 q9 Cash.NSARules.nat_one
                                             have q33 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                             have q34 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                                             let q35 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
                                             have q36 := Tropic.X.NF.scale q5 q9 q31 q35 q35 0 1 0 0 rfl q32 (Tropic.X.NF.one q5) q34
                                             let q37 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                             let q38 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q35 q37
                                             have q39 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q37 q35
                                             have q40 := Tropic.X.NF.add q5 q11 q31 (q11 + q31) q37 q35 q38 (@Eq.refl (Hy ℝ) (q11 + q31)) (Tropic.X.NF.atom q5 q11) q36 q39
                                             have q41 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
                                             have q42 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                                             have q43 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q35 q37
                                             have q44 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q34 q42 q43
                                             have q45 := Tropic.X.NF.scale q5 (q11 + q31) (hnatCast (HFinset.card l + 1)) q38 q38 0 1 0 0 rfl (@Tropic.Op.aliasEq q5 _ _ (@Cash.NSARules.nat_add _ _)) q40 q44
                                             have q46 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q47 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                             have q48 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                             have q49 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q47 q48
                                             have q50 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                             have q51 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q49 q46 q50
                                             have q52 := Tropic.X.NF.sub _ _ _ _ _ _ _ q30 (Tropic.X.NF.atom q5 q2) q45 q51
                                             have q53 := Tropic.X.Map.weak q5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card f) (HFinset.card l + 1)
                                             have q54 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q2 (hnatCast (HFinset.card l + 1)))) q53 t
                                             have q55 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
                                             have q56 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q57 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q47 q56 q55
                                             have q58 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q57 q46 q55
                                             have q59 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q2 _ _ _ q52 q54) q58
                                             have q61 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩)
                                               (⟨0, 1, 0⟩) rfl
                                             have q62 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ)
                                               (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))))
                                             have q63 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q46 q62
                                             have q65 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1)
                                               (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
                                             have q66 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q47 q65
                                             have q68 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩)
                                               (⟨1, 0, 0⟩) rfl
                                             have q78 := fun (q1 : ¬Scale.Mod locTier q2) => have q27 := (fun (q20 : Tropic.Cmp q5 q14 q2 q9) => have q23 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q12 q20 (Tropic.Step.cmp_z q5
                                               (Scale.v locTier) q2 q9 q1) (Tropic.Mag.leftMark _ _ _ _ q22) :); have q25 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q21 q1 q10 _ q23 q24 :); (Tropic.Mag.finish _ _
                                               (Tropic.Mag.joinOut _ _ _ _ q18 q25) :) :); have q28 := (Tropic.X.D.small _ true _ true q9 _ (Tropic.X.NF.one q5) q27 :); have q72 := (fun (q19 : ¬Tropic.Cmp q5 q14 q2 q11) =>
                                               have q60 := (Tropic.X.D.small q5 true q2 true q11 q37 (Tropic.X.NF.atom q5 q11) q19 :); have q64 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q60 q61) q59 q63 :);
                                               have q67 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q28 q29) q64 q66 :); have q69 := (Tropic.X.D.doneNeg _ _ _ _ _ q67 (Tropic.X.NF.atom q5 q2) q68 :);
                                               have q70 := (Tropic.Step.sign_zero q5 q2 (Cash.NSARules.nat_nonneg (HFinset.card f)) q69 :); (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1 q70 :) :);
                                               have q73 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q72) (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _
                                               (@Tropic.spot_intro q5 _ 3 q11 7 rfl rfl) _ _ q12 small q73 (@Tropic.Mag.rightMark q5 _ q14 _ q22) :); have q75 := (Tropic.Mag.plus _ _ _ _ q74 _ (@Tropic.Mag.weak q5 _ _ q14 q2 _ q21 q11 _
                                               (@Tropic.spot_intro q5 _ 3 q11 7 rfl rfl) (Classical.byContradiction q72) (Tropic.Step.cmp_z q5 (Scale.v locTier) q2 q9 q1) (Tropic.Mag.leftMark _ _ _ _ q22)) :);
                                               have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ (@Tropic.spot_intro q5 _ 2 q2 7 rfl rfl) q1 q10 _ q75 (@Tropic.checked q5 _ _ 7 rfl rfl) :);
                                               (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q18 q76) :)
                                             exact Classical.byContradiction q78),k,h⟩
  intro a j m; obtain ⟨z,_,i,_,rfl⟩ := (mem w ..).mp m; exact d _ _

theorem produces (coarse : ledgerD ≤ G) (go : Gossip V) (np : NoPort V) :
    Produces V := by
  intro U hu mu l ml
  have sm : locTier.Small U := ⟨hu,mu⟩
  obtain ⟨A,a,w,p,f,c,d,mf,g,k⟩ := augment U l ml
  obtain ⟨_,_,_,st,q,r,u⟩ := bundle coarse go np f mf
  obtain ⟨_,_,_,st',surf,flat,loud,b⟩ := drop st q r u
  obtain ⟨i,s,off,sub,no⟩ := ring_pivot surf flat b loud (Two.stack np.2.1 st') p g
  have cs : pebble.Mod (HFinset.card s) := by
    have ct : HFinset.card s ≤ HFinset.card (pair p) := by
      (suffices qqq0 : ∀ (x44 : Type), ∀ (x45 : Finset x44), ∀ (x46 : Ports x44), (∀ ⦃x47 : x44⦄, (x47 ∈ x45) → @Membership.mem x44 (Finset x44) _ (@insert x44 (Finset x44) (@Finset.instInsert x44 (fun a b => Classical.propDecidable
         (a = b))) x46.a ({x46.b})) x47) → @LE.le ℕ _ (Finset.card x45) (@Finset.card x44 (@insert x44 (Finset x44) (@Finset.instInsert x44 (fun a b => Classical.propDecidable (a = b))) x46.a ({x46.b}))) from (by
          set_option backward.isDefEq.respectTransparency false in
          have qq46 := fun (qq1 : ShelfModel.Stage) => have qq44 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 A qq2) => have qq42 := (fun (qq4 : Reidx qq1) (qq5 : (i : ShelfModel.Sample) → Finset (qq2 (qq4.run i)))
            (qq6 : Rep qq4.stage s qq5) => have qq40 := (fun (qq7 : Reidx qq4.stage) (qq8 : (i : ShelfModel.Sample) → Ports (qq2 (qq4.run (qq7.run i)))) (qq9 : Rep qq7.stage p qq8) => have qq23 := (fun (qq10 : NSA.Obj.El A)
            (qq11 : Reidx qq7.stage) (qq12 : (i : ShelfModel.Sample) → qq2 (qq4.run (qq7.run (qq11.run i)))) (qq13 : Rep qq11.stage qq10 qq12) => have qq14 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq7) qq11 :);
            have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run (qq11.run i)))) (@Transfer.Prog.models_empty qq11.stage) qq14 :);
            have qq16 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset A) _ s _ (fun i => qq5 (qq7.run (qq11.run i))) qq15 (Rep.reidx (Rep.reidx qq6 qq7) qq11) :); have qq17 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.1.2) A _ qq10 _ qq12 qq16 qq13 :); have qq18 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq17 :); have qq19 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 A p) _
            (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq15 (@Rep.reidx _ _ _ p qq8 qq9 qq11)) :); have qq20 := (@Transfer.Prog.models_push qq11.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A)
            (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p) (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq7.run (qq11.run i)))⟩) (fun (x64 : ShelfModel.Sample) => @insert (qq2 (qq4.run
            (qq7.run (qq11.run x64)))) (Finset (qq2 (qq4.run (qq7.run (qq11.run x64))))) (@Finset.instInsert (qq2 (qq4.run (qq7.run (qq11.run x64)))) (fun a b => Classical.propDecidable (a = b))) ((qq8 (qq11.run x64)).a)
            ({(qq8 (qq11.run x64)).b})) qq15 qq19 :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) A _ qq10 _ qq12 qq20 qq13 :); have qq22 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ qq21 :);
            (Transfer.tr_arrow _ _ _ _ qq18 qq22 :) :); have qq24 := (Transfer.tr_all _ _ (fun ⦃i⦄ => i ∈ s → i ∈ pair p) (fun (x55 : ShelfModel.Sample) => fun ⦃x56 : qq2 (qq4.run (qq7.run x55))⦄ => (x56 ∈ qq5
            (qq7.run x55)) → @Membership.mem (qq2 (qq4.run (qq7.run x55))) (Finset (qq2 (qq4.run (qq7.run x55)))) _ (@insert (qq2 (qq4.run (qq7.run x55))) (Finset (qq2 (qq4.run (qq7.run x55)))) (@Finset.instInsert (qq2 (qq4.run
            (qq7.run x55))) (fun a b => Classical.propDecidable (a = b))) ((qq8 x55).a) ({(qq8 x55).b})) x56) (Rep.reidx (Rep.reidx qq3 qq4) qq7) qq23 :); have qq39 := (fun (qq25 : Reidx qq7.stage)
            (qq26 : ∀ (x57 : ShelfModel.Sample), ∀ ⦃x58 : qq2 (qq4.run (qq7.run (qq25.run x57)))⦄, (x58 ∈ qq5 (qq7.run (qq25.run x57))) → @Membership.mem (qq2 (qq4.run (qq7.run (qq25.run x57)))) (Finset (qq2 (qq4.run (qq7.run
            (qq25.run x57))))) _ (@insert (qq2 (qq4.run (qq7.run (qq25.run x57)))) (Finset (qq2 (qq4.run (qq7.run (qq25.run x57))))) (@Finset.instInsert (qq2 (qq4.run (qq7.run (qq25.run x57)))) (fun a b => Classical.propDecidable (a = b)))
            ((qq8 (qq25.run x57)).a) ({(qq8 (qq25.run x57)).b})) x58) => have qq27 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 A s) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty qq25.stage) (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx qq3 qq4) qq7) qq25)) (@Rep.reidx _ _ _ s _ (Rep.reidx qq6 qq7) qq25)) :); have qq28 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i => Finset.card (qq5 (qq7.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq27 :); have qq29 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq4) qq7) qq25 :);
            have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => qq2 (qq4.run (qq7.run (qq25.run i)))) (@Transfer.Prog.models_empty qq25.stage) qq29 :);
            have qq31 := (Transfer.Prog.rep_read _ _ _ _ _ (@pair._proof_1 A p) _ (@Transfer.Prog.models_push _ _ _ _ _ p _ _ qq30 (@Rep.reidx _ _ _ p qq8 qq9 qq25)) :); have qq32 := (@Transfer.Prog.models_push qq25.stage
            ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (pair p) (fun i => ⟨PUnit.unit, qq2 (qq4.run (qq7.run (qq25.run i)))⟩)
            (fun (x62 : ShelfModel.Sample) => @insert (qq2 (qq4.run (qq7.run (qq25.run x62)))) (Finset (qq2 (qq4.run (qq7.run (qq25.run x62))))) (@Finset.instInsert (qq2 (qq4.run (qq7.run (qq25.run x62)))) (fun a b =>
            Classical.propDecidable (a = b))) ((qq8 (qq25.run x62)).a) ({(qq8 (qq25.run x62)).b})) qq30 qq31 :); have qq33 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 A (pair p)) _ qq32 :);
            have qq34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card (pair p)) _ (fun (x65 : ShelfModel.Sample) => @Finset.card (qq2 (qq4.run (qq7.run (qq25.run x65)))) (@insert (qq2 (qq4.run (qq7.run
            (qq25.run x65)))) (Finset (qq2 (qq4.run (qq7.run (qq25.run x65))))) (@Finset.instInsert (qq2 (qq4.run (qq7.run (qq25.run x65)))) (fun a b => Classical.propDecidable (a = b))) ((qq8 (qq25.run x65)).a)
            ({(qq8 (qq25.run x65)).b}))) qq28 qq33 :); have qq35 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq34 :); have qq37 := (fun (qq36 : ShelfModel.Sample) => qqq0 _ _ _ (qq26 qq36) :); (Transfer.doneBase qq25.stage _
            (Transfer.finish _ _ qq35 qq37) :) :); (Transfer.dischargeProof _ _ _ sub _ qq24 qq39 :) :); (Transfer.discharge _ _ (Pier A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
            (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 _ _ A qq2 qq3 qq4))) qq40 :) :); (Transfer.discharge _ _ (HFinset A) _ _ (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ A _ qq2
            (@Transfer.Prog.models_empty qq1) qq3)) qq42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq44 :)
          exact Transfer.doneClose _ _ qq46); rename_i qqc4 _ _ qqc1 _; clear A a w p f c d mf g k qqc4 q r u qqc1 surf flat loud b i s off sub no; intro A s p sub); exact Finset.card_le_card sub
    rw [pair_size] at ct
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 : (Hy ℝ) := hnatCast (HFinset.card s)
     have qq4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let qq5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq4 }
     let qq6 := Q 5
     have qq8 := fun (qq3 : Tropic.Good qq5 false false qq6) => @Iff.mp (0 < qq6) (¬Tropic.Good qq5 true true qq6) (Tropic.Op.ltNot qq5 (Tropic.Step.zero qq5) qq6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq5 qq6 true qq3)
     let qq9 := Tropic.Step.one qq5
     have qq10 := Tropic.Step.cmp_link qq5 (Scale.v (QS 5)) qq6 qq9 (@And.right _ _ (@QS_cmp _)) qq8
     have qq11 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq9) (Tropic.fork qq5 1 (fun h => qq6) fun h => qq2) }) 0 qq9 5 rfl rfl
     have qq12 := Tropic.spot_intro qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq9) (Tropic.fork qq5 1 (fun h => qq6) fun h => qq2) }) 1 qq6 5 rfl rfl
     have qq13 := @Iff.mp _ (¬Tropic.Cmp qq5 (Tropic.Step.two qq5) qq6 qq9) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have qq14 := Tropic.Mag.rootMark qq5 (Tropic.Mag.join qq5 (Tropic.Step.two qq5) (Scale.v (QS 5)))
     have qq15 := Tropic.Mag.weak _ _ _ _ _ _ qq12 _ _ qq11 (And.right (QS_cmp 5)) qq8 (Tropic.Mag.rightMark _ _ _ _ qq14)
     have qq16 := Tropic.checked qq5 ({ base := 5, env := Tropic.fork qq5 0 (fun h => qq9) (Tropic.fork qq5 1 (fun h => qq6) fun h => qq2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 5 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 5 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 5 1))))) 5 rfl rfl
     have qq17 := Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _ qq12 qq13 qq10 _ qq15 qq16
     have qq20 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq21 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) qq20 rfl
     have qq22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have qq23 := Tropic.Op.aliasEq qq5 (hnatCast 2) 2 (@Cash.NSARules.nat_num _ qq22)
     have qq24 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq20 rfl
     have qq25 := Tropic.X.NF.scale qq5 qq9 2 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup qq5))) 0 2 1 0 rfl (Tropic.Op.castRow qq5 2) (Tropic.X.NF.one qq5) qq24
     have qq26 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup qq5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq20 rfl
     have qq27 := Tropic.X.NF.scale qq5 2 (hnatCast 2) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨2, 0, 0⟩)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) 0 1 0 0 rfl qq23 qq25 qq26
     have qq28 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have qq29 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
     have qq30 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq28 qq29
     have qq31 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq5 qq2 (hnatCast 2)) (Tropic.X.NF.atom qq5 qq2) qq27 qq30
     have qq32 := Tropic.X.Map.weak qq5 (NSA.Obj.El (fixed ℕ)) Cash.NSARules.instEmbeddingElFixedNatReal (HFinset.card s) 2
     have qq33 := @Iff.mp _ (Tropic.Good qq5 true true (Tropic.Op.sub qq5 qq2 (hnatCast 2))) qq32 ct
     have qq34 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have qq35 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq5))
     have qq36 := @Cash.Proof.both _ (Tropic.X.NF.setup qq5) _ _ _ _ _ _ _ qq28 qq34 qq35
     have qq37 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq2 _ _ _ qq31 qq33) qq36
     have qq38 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))))
     have qq39 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq5) _ _ _ _ _ qq28 qq38
     have qq41 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq5) qq2 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have qq50 := fun (qq1 : ¬Scale.Mod pebble qq2) => have qq45 := (fun (qq18 : ¬Tropic.Cmp qq5 (Tropic.Step.two qq5) qq2 qq9) => have qq19 := (Tropic.X.D.small _ true _ true qq9 _ (Tropic.X.NF.one qq5) qq18 :);
       have qq40 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ qq19 qq21) qq37 qq39 :); have qq42 := (Tropic.X.D.doneNeg _ _ _ _ _ qq40 (Tropic.X.NF.atom qq5 qq2) qq41 :); have qq43 := (Tropic.Step.sign_zero qq5 qq2
       (Cash.NSARules.nat_nonneg (HFinset.card s)) qq42 :); (Tropic.Step.cmp_z qq5 (Scale.v (QS 5)) qq2 qq9 qq1 qq43 :) :); have qq46 := (Tropic.Step.cmp_z qq5 (Scale.v (QS 5)) qq2 qq9 qq1 :); have qq47 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro qq5 _ 2 qq2 5 rfl rfl) _ _ qq11 (Classical.byContradiction qq45) qq46 (@Tropic.Mag.leftMark qq5 _ _ _ qq14) :); have qq48 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq11 _ _
       (@Tropic.spot_intro qq5 _ 2 qq2 5 rfl rfl) qq1 qq10 _ qq47 (@Tropic.checked qq5 _ _ 5 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq17 qq48) :)
     exact Classical.byContradiction qq50)
  obtain ⟨_,_,_,_,roll⟩ := pivot surf flat b off cs no
  obtain ⟨_,_,_,_,_,cool⟩ := roll.cool surf
  obtain ⟨W,_,_,st'',dock⟩ := cool.dock st' surf b
  exact ⟨W,Reed,inferInstance,_,st'',reed_card,
    dock.locate w l k (fun a j m h => d a j m (sub h)) c⟩

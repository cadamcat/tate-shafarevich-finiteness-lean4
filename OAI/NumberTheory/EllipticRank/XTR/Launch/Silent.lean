-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Stock

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

namespace Stock

open Classical in
def queue (j : ℕˢ) : HFinset Dot :=
  Transfer.Prog.read { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% ρ.1).2)) } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin
    (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% ρ.1).2)) }) => Finset (Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Fin (delta% (delta% (delta% ρ.1).1).2))) (fun
    (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% ρ.1).2)) }) => Set.Finite.toFinset (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq1 := @Subtype.property ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) hpb0
       have qq2 := @Set.subset_univ (Fin hpb0.val.fst.fst.snd × Bool × Fin hpb0.val.fst.snd) ({w | w.1.val < hpb0.val.snd})
       exact Set.Finite.subset (@Set.finite_univ _ qq1) qq2))) : ∀ (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% ρ.1).2)) }), Set.Finite {w : Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Fin (delta% (delta% (delta% ρ.1).1).2) | (delta% w.1).val < (delta% (delta% ρ.1).2)}) ρ)) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) => Finite (Fin (delta% (delta% (delta% ρ.1).1).2) × Bool × Fin (delta% (delta% ρ.1).2))) (HFinite Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (QN (OfNat.ofNat (nat_lit 509700000)))) (QN (OfNat.ofNat (nat_lit 506000000)))) j) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq1 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
       have qq2 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) qq1
       exact @inferInstance _ qq2))) (HFinset Dot) (by
      (set_option backward.isDefEq.respectTransparency false in
       have qq6 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
       have qq7 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) qq6
       let qq8 := GermKit.U.standard Type
       have qq37 := @inferInstance _ qq7
       have qq47 := fun (qq1 : ShelfModel.Stage) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty qq1) (@Transfer.tr_std qq1 Type Bool) :); have qq45 := (fun
         (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 509700000) qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :);
         have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq43 := (fun
         (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 (QN 506000000) qq4) => have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq14 := (Transfer.Prog.rep_readType _
         (fun ρ => Fin ρ.2) _ _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bank _ (fun i => Fin (qq4 i)) qq12 qq14 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq15 :);
         have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq4 i)) qq11 qq16 :); have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq17 :);
         have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i => Fin (qq2 i) × Bool × Fin (qq4 i)) (@Transfer.Prog.models_empty qq1) qq18 :); have qq20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
         Finite ρ.2) _ _ qq19 :); have qq41 := (fun (qq21 : Reidx qq1) (qq22 : ∀ (i : ShelfModel.Sample), Finite (Fin (qq2 (qq21.run i)) × Bool × Fin (qq4 (qq21.run i)))) => have qq25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
         (QN 509700000) _ (fun i => qq2 (qq21.run i)) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq3 qq21) :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i => qq4 (qq21.run i)) qq25
         (Rep.reidx qq5 qq21) :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq2 (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
         (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq3 qq21))) :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bit _ (fun i => Bool)
         (@Transfer.Prog.models_empty qq21.stage) (@Transfer.tr_std qq21.stage Type Bool) :); have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bank _ (fun i => Fin (qq4 (qq21.run i))) qq30
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq5 qq21))) :); have qq32 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ qq31 :); have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq4 (qq21.run i))) qq29 qq32 :); have qq34 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 × ρ.2) _ _ qq33 :); have qq35 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i => Fin (qq2 (qq21.run i)) × Bool × Fin (qq4 (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) qq34 :);
         have qq36 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq35 :); have qq39 := (fun (qq23 : ShelfModel.Sample → ℕ) (qq24 : Rep qq21.stage j qq23) => have qq27 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
         (fixed ℕ) _ j _ qq23 qq26 qq24 :); have qq28 := (@Transfer.Prog.models_assumeProof qq21.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ (Transfer.Prog.push
         ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) j)
         (@inferInstance _ qq7) (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq21.run i)⟩, qq4 (qq21.run i)⟩, qq23 i⟩) qq22 qq27 :); have qq38 := (@Transfer.Prog.fits qq21.stage
         ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun ρ => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ
         (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (HFinite Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
         (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) j) qq37) (HFinset Dot) (fun i =>
         ⟨⟨⟨⟨PUnit.unit, qq2 (qq21.run i)⟩, qq4 (qq21.run i)⟩, qq23 i⟩, qq22 i⟩) qq28 qq36 :); (Transfer.doneBase qq21.stage _ qq38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq21.stage Type ℕ) qq39 :) :);
         (Transfer.dischargeProof _ _ _ (@inferInstance _ qq7) _ (Transfer.tr_fact (IsHFinite Dot) _ qq20) qq41 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq43 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq45 :)
       exact Transfer.doneClose _ _ qq47))

@[simp] theorem queue_zero : queue 0 = ∅ := by (suffices qqq0 : ∀ (capture : ℕ), ∀ (x2 : ℕ), ∀ (x3 : Finite (Fin capture × Bool × Fin x2)), @Eq (Finset (Fin capture × Bool × Fin x2)) (@Set.Finite.toFinset (Fin capture × Bool × Fin x2)
                                                  (@Set.ofPred (Fin capture × Bool × Fin x2) (fun (w : Fin capture × Bool × Fin x2) => @LT.lt ℕ _ w.1.val (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0))) (@queue._proof_1 (@Subtype.mk
                                                  ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (@Sigma.mk ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (⟨⟨PUnit.unit, capture⟩, x2⟩)
                                                  (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0)) x3))) ∅ from (by
                                                   set_option backward.isDefEq.respectTransparency false in
                                                   have qq6 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
                                                   have qq7 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) qq6
                                                   let qq8 := GermKit.U.standard Type
                                                   let qq47 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                                                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) 0
                                                   have qq57 := @inferInstance _ qq7
                                                   have qq67 := fun (qq23 : ShelfModel.Stage) => have qq31 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty qq23)
                                                     (@Transfer.tr_std qq23 Type Bool) :); have qq65 := (fun (qq24 : ShelfModel.Sample → ℕ) (qq25 : Rep qq23 (QN 509700000) qq24) => have qq28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ repeats _ qq24 (@Transfer.Prog.models_empty qq23) qq25 :); have qq29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq28 :); have qq30 := (Transfer.Prog.models_push _
                                                     (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq24 i)) (@Transfer.Prog.models_empty qq23) qq29 :); have qq63 := (fun (qq26 : ShelfModel.Sample → ℕ) (qq27 : Rep qq23 (QN 506000000) qq26) =>
                                                     have qq32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ qq26 (@Transfer.Prog.models_empty qq23) qq27 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Fin ρ.2) _ _ qq32 :); have qq34 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bank _ (fun i => Fin (qq26 i)) qq31 qq33 :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     ρ.1.2 × ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq26 i)) qq30 qq35 :); have qq37 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => ρ.1.2 × ρ.2) _ _ qq36 :); have qq38 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i => Fin (qq24 i) × Bool × Fin (qq26 i))
                                                     (@Transfer.Prog.models_empty qq23) qq37 :); have qq39 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq38 :); have qq61 := (fun (qq40 : Reidx qq23)
                                                     (qq41 : ∀ (i : ShelfModel.Sample), Finite (Fin (qq24 (qq40.run i)) × Bool × Fin (qq26 (qq40.run i)))) => have qq44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                     (QN 509700000) _ (fun i => qq24 (qq40.run i)) (@Transfer.Prog.models_empty qq40.stage) (Rep.reidx qq25 qq40) :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
                                                     (QN 506000000) _ (fun i => qq26 (qq40.run i)) qq44 (Rep.reidx qq27 qq40) :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq24 (qq40.run i)))
                                                     (@Transfer.Prog.models_empty qq40.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq40.stage)
                                                     (Rep.reidx qq25 qq40))) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty qq40.stage)
                                                     (@Transfer.tr_std qq40.stage Type Bool) :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bank _ (fun i => Fin (qq26 (qq40.run i))) qq50
                                                     (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq40.stage) (Rep.reidx qq27 qq40))) :);
                                                     have qq52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq51 :); have qq53 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq26
                                                     (qq40.run i))) qq49 qq52 :); have qq54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq53 :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i =>
                                                     Fin (qq24 (qq40.run i)) × Bool × Fin (qq26 (qq40.run i))) (@Transfer.Prog.models_empty qq40.stage) qq54 :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq55 :);
                                                     have qq59 := (fun (qq42 : ShelfModel.Sample → ℕ) (qq43 : @Rep qq40.stage (fixed ℕ) (fun i => ℕ) 0 qq42) => have qq46 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ 0 _ qq42 qq45 qq43 :); have qq48 := (@Transfer.Prog.models_assumeProof qq40.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite
                                                     (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ qq47 (@inferInstance _ qq7) (fun i => ⟨⟨⟨PUnit.unit, qq24 (qq40.run i)⟩, qq26 (qq40.run i)⟩, qq42 i⟩) qq41 qq46 :);
                                                     have qq58 := (@Transfer.Prog.fits qq40.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset
                                                     (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun ρ => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof
                                                     ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (HFinite Dot) qq47 qq57) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, qq24 (qq40.run i)⟩, qq26
                                                     (qq40.run i)⟩, qq42 i⟩, qq41 i⟩) qq48 qq56 :); (Transfer.doneBase qq40.stage _ qq58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq40.stage Type ℕ) qq59 :) :);
                                                     (Transfer.dischargeProof _ _ _ (@inferInstance _ qq7) _ (Transfer.tr_fact (IsHFinite Dot) _ qq39) qq61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq23 Type ℕ) qq63 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq23 Type ℕ) qq65 :)
                                                   have qq90 := fun (qq1 : ShelfModel.Stage) => have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty qq1)
                                                     (@Transfer.tr_std qq1 Type Bool) :); have qq88 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (QN 509700000) qq2) => have qq9 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                     (fixed ℕ) _ repeats _ qq2 (@Transfer.Prog.models_empty qq1) qq3 :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _
                                                     (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq2 i)) (@Transfer.Prog.models_empty qq1) qq10 :); have qq86 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 (QN 506000000) qq4) =>
                                                     have qq13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq14 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     Fin ρ.2) _ _ qq13 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Bank _ (fun i => Fin (qq4 i)) qq12 qq14 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     ρ.1.2 × ρ.2) _ _ qq15 :); have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq4 i)) qq11 qq16 :); have qq18 := (Transfer.Prog.rep_readType _
                                                     (fun ρ => ρ.1.2 × ρ.2) _ _ qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i => Fin (qq2 i) × Bool × Fin (qq4 i))
                                                     (@Transfer.Prog.models_empty qq1) qq18 :); have qq20 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ qq19 :); have qq84 := (fun (qq21 : Reidx qq1)
                                                     (qq22 : ∀ (i : ShelfModel.Sample), Finite (Fin (qq2 (qq21.run i)) × Bool × Fin (qq4 (qq21.run i)))) => have qq68 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509700000) _
                                                     (fun i => qq2 (qq21.run i)) (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq3 qq21) :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ (fun i =>
                                                     qq4 (qq21.run i)) qq68 (Rep.reidx qq5 qq21) :); have qq70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) qq69 (@Transfer.tr_std qq21.stage ℕ 0) :);
                                                     have qq71 := (@Transfer.Prog.models_assumeProof qq21.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ qq47 qq57 (fun i =>
                                                     ⟨⟨⟨PUnit.unit, qq2 (qq21.run i)⟩, qq4 (qq21.run i)⟩, 0⟩) qq22 qq70 :); have qq72 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ qq67) _ qq71 :);
                                                     have qq73 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Block _ (fun i => Fin (qq2 (qq21.run i))) (@Transfer.Prog.models_empty qq21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                     (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq3 qq21))) :); have qq74 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type) qq8 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty qq21.stage) (@Transfer.tr_std qq21.stage Type Bool) :); have qq75 := (Transfer.Prog.models_push _ (fun ρ =>
                                                     Type) qq8 _ Bank _ (fun i => Fin (qq4 (qq21.run i))) qq74 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                     (@Transfer.Prog.models_empty qq21.stage) (Rep.reidx qq5 qq21))) :); have qq76 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq75 :);
                                                     have qq77 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Pairing _ (fun i => Bool × Fin (qq4 (qq21.run i))) qq73 qq76 :); have qq78 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                     ρ.1.2 × ρ.2) _ _ qq77 :); have qq79 := (Transfer.Prog.models_push _ (fun ρ => Type) qq8 _ Dot _ (fun i => Fin (qq2 (qq21.run i)) × Bool × Fin (qq4 (qq21.run i)))
                                                     (@Transfer.Prog.models_empty qq21.stage) qq78 :); have qq80 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Dot) _ qq79 :); have qq82 := (fun
                                                     (qq81 : ShelfModel.Sample) => qqq0 _ _ (qq22 qq81) :); have qq83 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (queue 0) _ _ _ qq72 qq80) qq82 :);
                                                     (Transfer.doneBase qq21.stage _ qq83 :) :); (Transfer.dischargeProof _ _ _ (id (@inferInstance _ qq7)) _ (Transfer.tr_fact (IsHFinite Dot) _ qq20) qq84 :) :);
                                                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq86 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq88 :)
                                                   exact Transfer.doneClose _ _ qq90); intro capture capture capture); simp

set_option maxHeartbeats 4000000 in
theorem append (j : Block) :
    ∃ p, Rect (queue (hval j)) (queue (hval j+1))
      (himage p (ink full)) ∅ := by
  unfold Rect
  let k := first
  let p : HPerm Dot := @Transfer.Prog.read (@Sigma (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2))) (fun ρ => Fin
    (delta% (delta% (delta% ρ.1).1).2))) (fun ρ => Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Fin (delta% (delta% (delta% ρ.1).1).2) ≃ Fin (delta% (delta% (delta% (delta% ρ.1).1).1).2) × Bool × Fin
    (delta% (delta% (delta% ρ.1).1).2)) (fun ρ => Equiv.prodCongr (Equiv.swap ⟨0, ((fun hpb0 => (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q1 := @Subtype.property ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) hpb0.fst
                            exact first._proof_1 (⟨⟨PUnit.unit, hpb0.fst.val.fst.snd⟩, q1⟩)))) : ∀ (ρ : @Sigma (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2))) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2))), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) ((delta% (delta% (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) (delta% ρ.2)) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (delta% ρ.1).2).1).2))) ρ⟩ (delta% ρ.2)) (Equiv.refl (Bool × Fin (delta% (delta% (delta% ρ.1).1).2)))) (@Transfer.Prog.push (@Subtype ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2))) (fun ρ => Fin (delta% (delta% (delta% ρ.1).1).2)) Block (@Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (delta% (delta% ρ.1).2)) (0 < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            exact id reps))) j) (HPerm Dot) (by
                           (set_option backward.isDefEq.respectTransparency false in
                            have q30 := id reps
                            have q39 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :); have q37 := (fun
                              (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 q4 q3 :); have q6 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                              ρ.1.2 < ρ.2) _ _ q5 :); have q36 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), 0 < q2 (q7.run i)) => have q34 := (fun (q9 : Reidx q7.stage) (q10 : (i : ShelfModel.Sample) → Fin (q2 (q7.run
                              (q9.run i)))) (q11 : Rep q9.stage j q10) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 509700000) _ (fun i => q2 (q7.run (q9.run i))) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx
                              (Rep.reidx q3 q7) q9) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Block _ (fun i => Fin (q2 (q7.run (q9.run i)))) (@Transfer.Prog.models_empty q9.stage)
                              (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q7) q9))) :);
                              have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type Bool) :); have q32 := (fun
                              (q12 : ShelfModel.Sample → ℕ) (q13 : Rep q9.stage (QN 506000000) q12) => have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (QN 506000000) _ q12 q15 q13 :);
                              have q17 := (@Transfer.Prog.models_assumeProof q9.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ)
                              (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) (id reps) (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q9.run i))⟩, q12 i⟩) (fun (q14 : ShelfModel.Sample) => q8
                              (q9.run q14)) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2) Block _ j _ q10 q17 q11 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q12
                              (@Transfer.Prog.models_empty q9.stage) q13 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                              (GermKit.U.standard Type) _ Bank _ (fun i => Fin (q12 i)) q20 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type)
                              (GermKit.U.standard Type) _ Pairing _ (fun i => Bool × Fin (q12 i)) q19 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) (GermKit.U.standard Type) _ Dot _ (fun i => Fin (q2 (q7.run (q9.run i))) × Bool × Fin (q12 i)) (@Transfer.Prog.models_empty q9.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type)
                              (GermKit.U.standard Type) _ Dot _ (fun i => Fin (q2 (q7.run (q9.run i))) × Bool × Fin (q12 i)) q27 q26 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :);
                              have q31 := (@Transfer.Prog.fits q9.stage ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) × Fin ρ.1.1.2) (fun ρ =>
                              Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2 ≃ Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2) (fun ρ => Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.2⟩⟩ ρ.2) (Equiv.refl (Bool × Fin ρ.1.1.2)))
                              (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) => Fin ρ.1.1.2) Block
                              (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat (nat_lit 0) < ρ.1.2) (OfNat.ofNat (nat_lit 0) < repeats) (Transfer.Prog.push
                              ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (QN (OfNat.ofNat (nat_lit 509700000)))) (QN
                              (OfNat.ofNat (nat_lit 506000000)))) q30) j) (HPerm Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q7.run (q9.run i))⟩, q12 i⟩, q8 (q9.run i)⟩, q10 i⟩) q18 q29 :); (Transfer.doneBase q9.stage _ q31 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9.stage Type ℕ) q32 :) :); (Transfer.discharge _ _ Block _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                              (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q7))) q34 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q6 q36 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q37 :)
                            exact Transfer.doneClose _ _ q39))
  refine ⟨p,?_⟩
  (suffices q0 : ∀ (capture : ℕ), ∀ (x5 : ℕ), ∀ (x6 : Fin capture), ∀ (x7 : Finite (Fin capture × Bool × Fin x5)), ∀ (x8 : @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) capture), ∀ (x9 : @LT.lt ℕ _ (@OfNat.ofNat ℕ
     (nat_lit 0) Zero.toOfNat0) capture), ∀ (x10 : Finite (Bool × Fin x5)), ∀ (i : Fin capture × Bool × Fin x5), @Or (@And (@Iff (i ∈ Set.Finite.toFinset (queue._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6.val⟩, x7⟩)) (@Membership.mem
     (Fin capture × Bool × Fin x5) (Finset (Fin capture × Bool × Fin x5)) _ (@Set.Finite.toFinset (Fin capture × Bool × Fin x5) (@Set.ofPred (Fin capture × Bool × Fin x5) (fun (w : Fin capture × Bool × Fin x5) => @LT.lt ℕ _ w.1.val
     (@HAdd.hAdd ℕ ℕ ℕ _ x6.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (queue._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6.val + 1⟩, x7⟩)) i)) (@Iff (i ∈ Finset.map (Equiv.toEmbedding (Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1
     ⟨⟨PUnit.unit, capture⟩, x8⟩⟩ x6) (Equiv.refl (Bool × Fin x5)))) (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x9⟩, Set.Finite.toFinset (oppSet._proof_1
                                                                                     ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x9⟩, Set.Finite.toFinset (oppSet._proof_1
     ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)⟩ } (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)))) (@Membership.mem (Fin capture × Bool × Fin x5) (Finset (Fin capture × Bool × Fin x5)) _ ∅ i))) (@And (@Iff
     (i ∈ Set.Finite.toFinset (queue._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6.val⟩, x7⟩)) (@Membership.mem (Fin capture × Bool × Fin x5) (Finset (Fin capture × Bool × Fin x5)) _ ∅ i)) (@Iff (i ∈ Finset.map (Equiv.toEmbedding
     (Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1 ⟨⟨PUnit.unit, capture⟩, x8⟩⟩ x6) (Equiv.refl (Bool × Fin x5))))
     (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x9⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)⟩⟩, u), inj' := ink._proof_6
                     ⟨⟨⟨⟨PUnit.unit, x5⟩, capture⟩, x9⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)⟩ } (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin x5⟩, ∅⟩, x10⟩)))) (@Membership.mem
     (Fin capture × Bool × Fin x5) (Finset (Fin capture × Bool × Fin x5)) _ (@Set.Finite.toFinset (Fin capture × Bool × Fin x5) (@Set.ofPred (Fin capture × Bool × Fin x5) (fun (w : Fin capture × Bool × Fin x5) => @LT.lt ℕ _ w.1.val
     (@HAdd.hAdd ℕ ℕ ℕ _ x6.val (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1)))) (queue._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6.val + 1⟩, x7⟩)) i))) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := QN 509700000
      let q7 := QN 506000000
      have q11 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
      have q12 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q11
      let q13 := GermKit.U.standard Type
      let q92 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q4) q7
      let q93 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) q92 (hval j)
      let q103 := HFinset Dot
      have q104 := @inferInstance _ q12
      have q114 := fun (q68 : ShelfModel.Stage) => have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q68) (@Transfer.tr_std q68 Type Bool) :); have q112 := (fun
        (q69 : ShelfModel.Sample → ℕ) (q70 : Rep q68 q4 q69) => have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q69 (@Transfer.Prog.models_empty q68) q70 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q69 i)) (@Transfer.Prog.models_empty q68) q74 :); have q110 := (fun (q71 : ShelfModel.Sample → ℕ) (q72 : Rep q68 q7 q71) =>
        have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q71 (@Transfer.Prog.models_empty q68) q72 :); have q78 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q77 :); have q79 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q71 i)) q76 q78 :); have q80 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i =>
        Bool × Fin (q71 i)) q75 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q69 i) × Bool × Fin (q71 i))
        (@Transfer.Prog.models_empty q68) q82 :); have q84 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q83 :); have q108 := (fun (q85 : Reidx q68) (q86 : ∀ (i : ShelfModel.Sample), Finite (Fin (q69 (q85.run i)) × Bool × Fin
        (q71 (q85.run i)))) => have q89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q69 (q85.run i)) (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q70 q85) :); have q90 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q71 (q85.run i)) q89 (Rep.reidx q72 q85) :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q69 (q85.run i))) (@Transfer.Prog.models_empty q85.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q70 q85))) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _
        (fun i => Bool) (@Transfer.Prog.models_empty q85.stage) (@Transfer.tr_std q85.stage Type Bool) :); have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q71 (q85.run i))) q96
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q85.stage) (Rep.reidx q72 q85))) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q71 (q85.run i))) q95 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q99 :);
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q69 (q85.run i)) × Bool × Fin (q71 (q85.run i))) (@Transfer.Prog.models_empty q85.stage) q100 :); have q102 := (Transfer.Prog.rep_readType _
        (fun ρ => Finset ρ.2) _ _ q101 :); have q106 := (fun (q87 : ShelfModel.Sample → ℕ) (q88 : Rep q85.stage (hval j) q87) => have q91 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ q87 q90 q88 :);
        have q94 := (@Transfer.Prog.models_assumeProof q85.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ q93 (@inferInstance _ q12) (fun i => ⟨⟨⟨PUnit.unit, q69 (q85.run i)⟩, q71
        (q85.run i)⟩, q87 i⟩) q86 q91 :); have q105 := (@Transfer.Prog.fits q85.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2))
        (fun ρ => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2))
        (HFinite Dot) q93 q104) q103 (fun i => ⟨⟨⟨⟨PUnit.unit, q69 (q85.run i)⟩, q71 (q85.run i)⟩, q87 i⟩, q86 i⟩) q94 q102 :); (Transfer.doneBase q85.stage _ q105 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q85.stage Type ℕ) q106 :) :); (Transfer.dischargeProof _ _ _ (@inferInstance _ q12) _ (Transfer.tr_fact (IsHFinite Dot) _ q84) q108 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q68 Type ℕ) q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q68 Type ℕ) q112 :)
      let q149 := hval j + 1
      let q153 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ) (fixed ℕ) q92 q149
      have q172 := fun (q128 : ShelfModel.Stage) => have q136 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q128) (@Transfer.tr_std q128 Type Bool) :); have q170 := (fun
        (q129 : ShelfModel.Sample → ℕ) (q130 : Rep q128 q4 q129) => have q133 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q129 (@Transfer.Prog.models_empty q128) q130 :); have q134 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q129 i)) (@Transfer.Prog.models_empty q128) q134 :); have q168 := (fun (q131 : ShelfModel.Sample → ℕ)
        (q132 : Rep q128 q7 q131) => have q137 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q131 (@Transfer.Prog.models_empty q128) q132 :); have q138 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q137 :);
        have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q131 i)) q136 q138 :); have q140 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q139 :); have q141 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q131 i)) q135 q140 :); have q142 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _
        (fun i => Fin (q129 i) × Bool × Fin (q131 i)) (@Transfer.Prog.models_empty q128) q142 :); have q144 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q143 :); have q166 := (fun (q145 : Reidx q128)
        (q146 : ∀ (i : ShelfModel.Sample), Finite (Fin (q129 (q145.run i)) × Bool × Fin (q131 (q145.run i)))) => have q150 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q129 (q145.run i))
        (@Transfer.Prog.models_empty q145.stage) (Rep.reidx q130 q145) :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q131 (q145.run i)) q150 (Rep.reidx q132 q145) :);
        have q155 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q129 (q145.run i))) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage) (Rep.reidx q130 q145))) :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q145.stage)
        (@Transfer.tr_std q145.stage Type Bool) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q131 (q145.run i))) q156 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q145.stage) (Rep.reidx q132 q145))) :); have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ Pairing _ (fun i => Bool × Fin (q131 (q145.run i))) q155 q158 :); have q160 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q159 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _
        (fun i => Fin (q129 (q145.run i)) × Bool × Fin (q131 (q145.run i))) (@Transfer.Prog.models_empty q145.stage) q160 :); have q162 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q161 :); have q164 := (fun
        (q147 : ShelfModel.Sample → ℕ) (q148 : Rep q145.stage q149 q147) => have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q149 _ q147 q151 q148 :); have q154 := (@Transfer.Prog.models_assumeProof q145.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ q153 q104 (fun i => ⟨⟨⟨PUnit.unit, q129 (q145.run i)⟩, q131 (q145.run i)⟩, q147 i⟩) q146 q152 :);
        have q163 := (@Transfer.Prog.fits q145.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun ρ => Set.Finite.toFinset
        (Set.Finite.subset Set.finite_univ (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (HFinite Dot) q153 q104) q103
        (fun i => ⟨⟨⟨⟨PUnit.unit, q129 (q145.run i)⟩, q131 (q145.run i)⟩, q147 i⟩, q146 i⟩) q154 q162 :); (Transfer.doneBase q145.stage _ q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q145.stage Type ℕ) q164 :) :);
        (Transfer.dischargeProof _ _ _ q104 _ (Transfer.tr_fact (IsHFinite Dot) _ q144) q166 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q128 Type ℕ) q168 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q128 Type ℕ) q170 :)
      have q210 := id reps
      have q220 := fun (q180 : ShelfModel.Stage) => have q183 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q180) (@Transfer.tr_std q180 ℕ 0) :); have q218 := (fun
        (q181 : ShelfModel.Sample → ℕ) (q182 : Rep q180 q4 q181) => have q184 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q181 q183 q182 :); have q185 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 < ρ.2) _ _ q184 :); have q216 := (fun (q186 : Reidx q180) (q187 : ∀ (i : ShelfModel.Sample), 0 < q181 (q186.run i)) => have q214 := (fun (q188 : Reidx q186.stage) (q189 : (i : ShelfModel.Sample) → Fin (q181 (q186.run
        (q188.run i)))) (q190 : Rep q188.stage j q189) => have q194 := (fun (q193 : ShelfModel.Sample) => q187 (q188.run q193) :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q181 (q186.run
        (q188.run i))) (@Transfer.Prog.models_empty q188.stage) (Rep.reidx (Rep.reidx q182 q186) q188) :); have q199 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q181 (q186.run (q188.run i))))
        (@Transfer.Prog.models_empty q188.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q188.stage) (Rep.reidx (Rep.reidx q182 q186) q188))) :);
        have q200 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q188.stage) (@Transfer.tr_std q188.stage Type Bool) :); have q212 := (fun (q191 : ShelfModel.Sample → ℕ)
        (q192 : Rep q188.stage q7 q191) => have q196 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ q191 q195 q192 :); have q197 := (@Transfer.Prog.models_assumeProof q188.stage ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ =>
        0 < ρ.1.2) _ q92 (id reps) (fun i => ⟨⟨PUnit.unit, q181 (q186.run (q188.run i))⟩, q191 i⟩) q194 q196 :); have q198 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2) Block _ j _ q189 q197 q190 :);
        have q201 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q191 (@Transfer.Prog.models_empty q188.stage) q192 :); have q202 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q201 :);
        have q203 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q191 i)) q200 q202 :); have q204 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q203 :); have q205 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q191 i)) q199 q204 :); have q206 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q205 :); have q207 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _
        (fun i => Fin (q181 (q186.run (q188.run i))) × Bool × Fin (q191 i)) (@Transfer.Prog.models_empty q188.stage) q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q181 (q186.run
        (q188.run i))) × Bool × Fin (q191 i)) q207 q206 :); have q209 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q208 :); have q211 := (@Transfer.Prog.fits q188.stage
        ((ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) × Fin ρ.1.1.2) (fun ρ => Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2 ≃ Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2) (fun ρ => Equiv.prodCongr (Equiv.swap
        ⟨0, first._proof_1 ⟨⟨PUnit.unit, ρ.1.1.1.2⟩, ρ.1.2⟩⟩ ρ.2) (Equiv.refl (Bool × Fin ρ.1.1.2))) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 } (fun
        (ρ : { ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.1.2 }) => Fin ρ.1.1.2) Block (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => OfNat.ofNat
        (nat_lit 0) < ρ.1.2) (OfNat.ofNat (nat_lit 0) < repeats) q92 q210) j) (HPerm Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q181 (q186.run (q188.run i))⟩, q191 i⟩, q187 (q188.run i)⟩, q189 i⟩) q198 q209 :);
        (Transfer.doneBase q188.stage _ q211 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q188.stage Type ℕ) q212 :) :); (Transfer.discharge _ _ Block _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q180 _ _ q4 q181 q182 q186))) q214 :) :); (Transfer.dischargeProof _ _ _ (id reps) _ q185 q216 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q180 Type ℕ) q218 :)
      have q273 := fun (q1 : ShelfModel.Stage) => have q271 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q269 := (fun (q5 : ShelfModel.Sample → ℕ) (q6 : Rep q1 q7 q5) => have q267 := (fun (q8 : Reidx q1)
        (q9 : (i : ShelfModel.Sample) → Fin (q2 (q8.run i))) (q10 : Rep q8.stage j q9) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q2 (q8.run i))) (@Transfer.Prog.models_empty q8.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q4 q2 q3 q8))) :); have q15 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q8.stage) (@Transfer.tr_std q8.stage Type Bool) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q8.run i))) q15
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q8.stage) (@Rep.reidx q1 _ _ q7 q5 q6 q8))) :); have q17 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q8.run i))) q14 q17 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :);
        have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Dot _ (fun i => Fin (q2 (q8.run i)) × Bool × Fin (q5 (q8.run i))) (@Transfer.Prog.models_empty q8.stage) q19 :); have q21 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        Finite ρ.2) _ _ q20 :); have q265 := (fun (q22 : Reidx q8.stage) (q23 : ∀ (i : ShelfModel.Sample), Finite (Fin (q2 (q8.run (q22.run i))) × Bool × Fin (q5 (q8.run (q22.run i))))) => have q24 := (Transfer.Prog.models_push _ (fun ρ =>
        ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q22.stage) (@Transfer.tr_std q22.stage ℕ 0) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q8.run (q22.run i))) q24
        (Rep.reidx (Rep.reidx q3 q8) q22) :); have q26 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q25 :); have q263 := (fun (q27 : Reidx q22.stage) (q28 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run (q22.run (q27.run i)))) =>
        have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q27.stage) (@Transfer.tr_std q27.stage ℕ 0) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ repeats _ (fun i => q2 (q8.run (q22.run (q27.run i)))) q29 (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q22) q27) :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q30 :); have q261 := (fun
        (q32 : Reidx q27.stage) (q33 : ∀ (i : ShelfModel.Sample), 0 < q2 (q8.run (q22.run (q27.run (q32.run i))))) => have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q32.stage) (@Transfer.tr_std q32.stage Type Bool) :); have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q8) q22) q27) q32 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ N _ (fun i => q5 (q8.run (q22.run (q27.run (q32.run i))))) (@Transfer.Prog.models_empty q32.stage) q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q36 :); have q38 := (Transfer.Prog.models_push _
        (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q8.run (q22.run (q27.run (q32.run i)))))) q34 q37 :); have q39 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run i)))))) (@Transfer.Prog.models_empty q32.stage) q39 :); have q41 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q40 :); have q259 := (fun
        (q42 : Reidx q32.stage) (q43 : ∀ (i : ShelfModel.Sample), Finite (Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run i)))))))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2
        (q8.run (q22.run (q27.run (q32.run (q42.run i)))))) (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q22) q27) q32) q42) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run i)))))))
        (@Transfer.Prog.models_empty q42.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q42.stage) (@Transfer.tr_std q42.stage Type Bool) :);
        have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run i))))))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q42.stage) (@Rep.reidx _ _ _ q7 _ q35 q42))) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run i))))))) q46 q49 :); have q51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q50 :); have q119 := (Rep.reidx
        (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j _ (@Rep.reidx _ _ _ j q9 q10 q22) q27) q32) q42 :); have q253 := (fun (q52 : NSA.Obj.El Dot) (q53 : Reidx q42.stage) (q54 : (i : ShelfModel.Sample) → Fin (q2 (q8.run (q22.run (q27.run
        (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))) => let q56 := (q53.stage :); fun (q55 : Rep q56 q52 q54) => have q57 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ repeats _ (fun i => q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (@Transfer.Prog.models_empty q56) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q8) q22) q27) q32) q42) q53) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Block _ (fun i => Fin (q2 (q8.run (q22.run
        (q27.run (q32.run (q42.run (q53.run i)))))))) (@Transfer.Prog.models_empty q56) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q56)
        (@Transfer.tr_std q56 Type Bool) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (@Transfer.Prog.models_empty q56)
        (@Rep.reidx _ _ _ q7 _ (@Rep.reidx _ _ _ q7 _ q35 q42) q53) :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Bank _ (fun i => Fin (q5 (q8.run
        (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q63 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i =>
        Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))) q59 q64 :); have q66 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q65 :); have q67 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q13 _ Dot _ (fun i => Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))) (@Transfer.Prog.models_empty q56) q66 :);
        have q116 := (fun (q115 : ShelfModel.Sample) => q23 (q27.run (q32.run (q42.run (q53.run q115)))) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run (q22.run (q27.run (q32.run (q42.run
        (q53.run i))))))) (@Transfer.Prog.models_empty q56) (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q22) q27) q32) q42) q53) :); have q118 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) q117 (@Rep.reidx _ _ _ q7 _ (@Rep.reidx _ _ _ q7 _ q35 q42) q53) :); have q120 := (Transfer.Prog.models_push _ (fun ρ =>
        Fin ρ.2) (HFin repeats) _ j _ (fun i => q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))) q57 (Rep.reidx q119 q53) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 repeats j) _ q120 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval j) _ (fun i => (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))).val) q118 q121 :); have q123 := (@Transfer.Prog.models_assumeProof q56
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ q93 q104 (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q5 (q8.run (q22.run (q27.run (q32.run
        (q42.run (q53.run i))))))⟩, (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))).val⟩) q116 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q114) _ q123 :);
        have q125 := (@Transfer.Prog.models_push q56 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q103 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Dot) (queue (hval j)) (fun i => ⟨PUnit.unit, Fin (q2 (q8.run
        (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Set.Finite.toFinset (Fin (q2 (q8.run (q22.run (q27.run (q32.run
        (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))) ({w | w.1.val < (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))).val}) (@Set.Finite.subset (@Prod (@Fin ((@Subtype.mk
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) Set.univ Set.finite_univ (@Set.ofPred (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (fun (w : @Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) => @LT.lt ℕ _ w.1.val ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.2))) (@Set.subset_univ (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (@Set.ofPred (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (fun (w : @Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) => @LT.lt ℕ _ w.1.val ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q23
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.2)))))) q67 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q52 _ q54 q125 q55 :);
        have q127 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q126 :); have q173 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat (hval j) 1) _ (@Transfer.Prog.models_push q56 _ _ _ _ _ _ _
        (@Transfer.Prog.models_push q56 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q56) q121) (@Transfer.tr_std q56 ℕ _)) :); have q174 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q149 _ (fun i => (q9 (q22.run
        (q27.run (q32.run (q42.run (q53.run i)))))).val + 1) q118 q173 :); have q175 := (@Transfer.Prog.models_assumeProof q56 ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ q153 q104
        (fun i => ⟨⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, (q9 (q22.run (q27.run (q32.run (q42.run
        (q53.run i)))))).val + 1⟩) q116 q174 :); have q176 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q172) _ q175 :); have q177 := (@Transfer.Prog.models_push q56 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q103
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Dot) (queue q149) (fun i => ⟨PUnit.unit, Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run
        (q42.run (q53.run i)))))))⟩) (fun (i : ShelfModel.Sample) => @Set.Finite.toFinset (Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))))
        ({w | w.1.val < (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))).val + 1}) (@Set.Finite.subset (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) Set.univ Set.finite_univ (@Set.ofPred (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (fun (w : @Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) => @LT.lt ℕ _ w.1.val ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.2))) (@Set.subset_univ (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (@Set.ofPred (@Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) (fun (w : @Prod (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.1.2)) (@Prod Bool (@Fin ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.1.2)))) => @LT.lt ℕ _ w.1.val ((@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i))))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42) q53 i)))))).1.2)))))) q67 q176 :); have q178 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q52 _ q54 q177 q55 :);
        have q179 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q178 :); have q222 := (fun (q221 : ShelfModel.Sample) => q28 (q32.run (q42.run (q53.run q221))) :); have q223 := (@Transfer.Prog.models_assumeProof q56
        ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.1.2) _ q92 q210 (fun i => ⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q5 (q8.run (q22.run (q27.run (q32.run (q42.run
        (q53.run i))))))⟩) q222 q118 :); have q224 := (Transfer.Prog.models_push _ (fun ρ => Fin ρ.1.1.2) Block _ j _ (fun i => q9 (q22.run (q27.run (q32.run (q42.run (q53.run i)))))) q223 (Rep.reidx q119 q53) :);
        have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q220) _ q224 :); have q226 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm Dot) _ p _ (fun i => Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1
        ⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q28 (q32.run (q42.run (q53.run i)))⟩⟩ (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (Equiv.refl (Bool × Fin (q5 (q8.run (q22.run (q27.run
        (q32.run (q42.run (q53.run i)))))))))) q67 q225 :); have q228 := (fun (q227 : ShelfModel.Sample) => q33 (q42.run (q53.run q227)) :); have q229 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q7 _ (fun i => q5 (q8.run
        (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (@Transfer.Prog.models_empty q56) (@Rep.reidx _ _ _ q7 _ (@Rep.reidx _ _ _ q7 _ q35 q42) q53) :); have q230 := (Rep.reidx (@Rep.reidx _ _ _ q4 _ (@Rep.reidx _ _ _ q4 _ (Rep.reidx
        (Rep.reidx (Rep.reidx q3 q8) q22) q27) q32) q42) q53 :); have q231 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) q229 q230 :);
        have q232 := (@Transfer.Prog.models_assumeProof q56 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q7) q4) OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2 (fun i => ⟨⟨PUnit.unit, q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run (q42.run
        (q53.run i))))))⟩) q228 q231 :); have q234 := (fun (q233 : ShelfModel.Sample) => q43 (q53.run q233) :); have q235 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Pairing) _
        (@Transfer.Prog.models_push q56 (PUnit.{1}) _ q13 _ _ _ _ (@Transfer.Prog.models_empty q56) q64) :); have q236 := (Transfer.Prog.models_push _ (fun ρ => Type) q13 _ Pairing _ (fun i => Bool × Fin (q5 (q8.run (q22.run (q27.run
        (q32.run (q42.run (q53.run i)))))))) (@Transfer.Prog.models_empty q56) q64 :); have q237 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset Pairing) _ ∅ _ (fun i => ∅) q236 q235 :);
        have q238 := (@Transfer.Prog.models_assumeProof q56 ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset Pairing)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Pairing) ∅) full._proof_1 (fun i => ⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩) q234 q237 :);
        have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ full._proof_1 ∅) _ q238 :); have q240 := (@Transfer.Prog.models_push q56 ({ ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ // OfNat.ofNat (nat_lit 0) < ρ.2 }) (fun ρ => Finset
        (Bool × Fin ρ.1.1.2)) Reads (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => 0 < ρ.2) (0 < repeats) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty q7) q4) OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2) full (fun i => ⟨⟨⟨PUnit.unit, q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run
        (q42.run (q53.run i))))))⟩, q33 (q42.run (q53.run i))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43
        (q53.run i)⟩)) q232 q239 :); have q241 := (Transfer.Prog.rep_read _ _ _ _ _ (ink._proof_3 full) _ q240 :); have q242 := (@Transfer.Prog.models_push q56 ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 ≃ ρ.2)) (fun ρ => Finset ρ.1.2) q103
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 ≃ ρ.2) (HPerm Dot) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Dot) p) (ink full) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q8.run (q22.run (q27.run
        (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1 ⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run
        (q53.run i))))))⟩, q28 (q32.run (q42.run (q53.run i)))⟩⟩ (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (Equiv.refl (Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))))⟩) (fun i =>
        Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q33 (q42.run
                       (q53.run i))⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43 (q53.run i)⟩)⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, q5
        (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q33 (q42.run (q53.run i))⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run
        (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43 (q53.run i)⟩)⟩ } (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43
        (q53.run i)⟩))) q226 q241 :); have q243 := (Transfer.Prog.rep_read _ _ _ _ _ (@himage._proof_1 Dot p (ink full)) _ q242 :); have q244 := (@Transfer.Prog.models_push q56 ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q103
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q13 Transfer.Prog.empty Dot) (himage p (ink full)) (fun i => ⟨PUnit.unit, Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run
        (q32.run (q42.run (q53.run i)))))))⟩) (fun i => Finset.map (Equiv.toEmbedding (Equiv.prodCongr (Equiv.swap ⟨0, first._proof_1 ⟨⟨PUnit.unit, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q28 (q32.run (q42.run
        (q53.run i)))⟩⟩ (q9 (q22.run (q27.run (q32.run (q42.run (q53.run i))))))) (Equiv.refl (Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))))))
        (Finset.map { toFun := fun u => (⟨0, ink._proof_1 ⟨⟨⟨⟨PUnit.unit, q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q33 (q42.run
                        (q53.run i))⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43 (q53.run i)⟩)⟩⟩, u), inj' := ink._proof_6 ⟨⟨⟨⟨PUnit.unit, q5
        (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q2 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i))))))⟩, q33 (q42.run (q53.run i))⟩, Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run
        (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43 (q53.run i)⟩)⟩ } (Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run (q53.run i)))))))⟩, ∅⟩, q43
        (q53.run i)⟩)))) q67 q243 :); have q245 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q52 _ q54 q244 q55 :); have q246 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q245 :);
        have q247 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.instEmptyCollectionEl._proof_1 Dot) _ q67 :); have q248 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q103 _ ∅ _ (fun i => ∅) q67 q247 :);
        have q249 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Dot _ q52 _ q54 q248 q55 :); have q250 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q249 :); have q251 := (Transfer.tr_and _ _ _ _
        (Transfer.tr_iff _ _ _ _ q127 q179) (Transfer.tr_iff _ _ _ _ q246 q250) :); (Transfer.tr_or _ _ _ _ q251 (@Transfer.tr_and q56 _ _ _ _ (@Transfer.tr_iff q56 _ _ _ _ q127 q250) (@Transfer.tr_iff q56 _ _ _ _ q246 q179)) :) :);
        have q254 := (@Transfer.tr_all.{0} q42.stage Dot (fun i => Fin (q2 (q8.run (q22.run (q27.run (q32.run (q42.run i)))))) × Bool × Fin (q5 (q8.run (q22.run (q27.run (q32.run (q42.run i))))))) (fun (i : NSA.Obj.El Dot) => (i ∈ queue
        (hval j) ↔ i ∈ queue q149) ∧ (i ∈ himage p (ink full) ↔ Membership.mem (γ := NSA.Obj.El q103) ∅ i) ∨ (i ∈ queue (hval j) ↔ Membership.mem (γ := NSA.Obj.El q103) ∅ i) ∧ (i ∈ himage p (ink full) ↔ i ∈ queue q149)) (fun
        (i : ShelfModel.Sample) (i_1 : Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) => Or (And (Iff
        (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Set.Finite.toFinset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.ofPred (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) fun
        (w : Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) => @LT.lt Nat instLTNat (@Fin.val (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@Prod.fst (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) w))
        (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Set.Finite.subset (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Set.univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))))
        (@Set.finite_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).2)
        (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun
        (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) =>
        @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2
        (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)
        (@Set.subset_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun
        (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) =>
        @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2
        (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)))) i_1)
        (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Set.Finite.toFinset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.ofPred (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) fun
        (w : Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) => @LT.lt Nat instLTNat (@Fin.val (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@Prod.fst (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) w))
        (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat
        (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Set.Finite.subset (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Set.univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))) (@Set.finite_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).2) (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) => @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2 (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w)) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2) (@Set.subset_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) => @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2 (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w)) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)))) i_1)) (Iff (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Finset.map (Prod
        (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Equiv.toEmbedding (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Equiv.prodCongr (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))
        (@Equiv.swap (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (instDecidableEqFin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.mk (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (first._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q28 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (Equiv.refl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Finset.map (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Function.Embedding.mk (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (fun (u : Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) => @Prod.mk (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Fin.mk (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (ink._proof_1
        (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i))))))) u) (ink._proof_6 (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit
        (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i))))))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit
        (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i)))))) i_1) (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))
        (@EmptyCollection.emptyCollection (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))
        (@Finset.instEmptyCollection (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) i_1))) (And (Iff
        (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Set.Finite.toFinset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.ofPred (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) fun
        (w : Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) => @LT.lt Nat instLTNat (@Fin.val (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@Prod.fst (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) w))
        (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Set.Finite.subset (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Set.univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))))
        (@Set.finite_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).2)
        (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun
        (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) =>
        @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2
        (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)
        (@Set.subset_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))
        (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun
        (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) =>
        @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat)
        fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2
        (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2)
        (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w))
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q23 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)))) i_1)
        (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@EmptyCollection.emptyCollection (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@Finset.instEmptyCollection (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) i_1)) (Iff (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))
        (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod
        (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Finset.map (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Equiv.toEmbedding (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Equiv.prodCongr (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Equiv.swap (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))
        (instDecidableEqFin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@Fin.mk (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
        (first._proof_1 (@Subtype.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q28 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (Equiv.refl (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (@Finset.map (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Function.Embedding.mk (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (fun
        (u : Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) => @Prod.mk (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Fin.mk (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) (ink._proof_1 (@Sigma.mk (@Subtype
        (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat
        (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i))))))) u) (ink._proof_6 (@Sigma.mk (@Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat
        (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (fun (ρ : @Subtype (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) => Finset
        (Prod Bool (Fin ρ.1.1.2))) (@Subtype.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (@Zero.toOfNat0 Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))) ρ.2) (@Sigma.mk (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q2 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q33 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit
        (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i))))))) (@Set.Finite.toFinset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@compl (Set (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.instCompl (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@SetLike.coe (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) (@Finset.instSetLike (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))) (oppSet._proof_1 (@Subtype.mk (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Type) => Finset ρ.2) => Finite ρ.1.2) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Type) => Finset ρ.2) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Type) PUnit.unit
        (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@EmptyCollection.emptyCollection (Finset (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instEmptyCollection (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))))) (q43 i)))))) i_1) (@Membership.mem (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool
        (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (@SetLike.instMembership (Finset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5
        (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))) (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))
        (@Finset.instSetLike (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))))))
        (@Set.Finite.toFinset (Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) (@Set.ofPred (Prod
        (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) fun (w : Prod (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))))) => @LT.lt Nat instLTNat (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@Prod.fst (Fin (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (Prod Bool (Fin (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))))) w)) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val
        (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (@Set.Finite.subset (Prod (Fin
        (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Set.univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)))) (@Set.finite_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).2) (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) => @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2 (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w)) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2) (@Set.subset_univ (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) (@Set.ofPred (Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) fun (w : Prod (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2))) => @LT.lt Nat instLTNat (@Fin.val (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2)
        (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2 (@Prod.fst (Fin (@Subtype.mk (@Sigma (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8
        (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.1.2) (Prod Bool (Fin (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool
        (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) =>
        Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run
        (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.1.2)) w)) (@Subtype.mk (@Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) => Nat) => Finite (Prod (Fin ρ.1.1.2) (Prod Bool (Fin ρ.1.2)))) (@Sigma.mk (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Nat) => Nat) (@Sigma.mk (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Nat) => Nat) (@Sigma.mk PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) PUnit.unit (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (q5 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22
        (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@Fin.val (q2 (@Reidx.run q1 q8 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i)))))) (q9 (@Reidx.run (@Reidx.stage q1 q8) q22 (@Reidx.run
        (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))))
        (@OfNat.ofNat Nat (nat_lit 1) (@One.toOfNat1 Nat Nat.instOne)))) (q23 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q8) q22) q27 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32 (@Reidx.run (@Reidx.stage
        (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q8) q22) q27) q32) q42 i))))).1.2)))) i_1)))) q51 q253 :); have q257 := (fun (q255 : ShelfModel.Sample) => q0 _ _ (q9 (q22.run (q27.run (q32.run (q42.run q255))))) (q23 (q27.run (q32.run
        (q42.run q255)))) (q28 (q32.run (q42.run q255))) (q33 (q42.run q255)) (q43 q255) :); (Transfer.doneBase q42.stage _ (Transfer.finish _ _ q254 q257) :) :); (Transfer.dischargeProof _ _ _ (id full._proof_1) _ (Transfer.tr_fact
        (IsHFinite Pairing) _ q41) q259 :) :); (Transfer.dischargeProof _ _ _ (id OAI.NumberTheory.RankCircuits.XTR.Player.first._proof_2) _ q31 q261 :) :); (Transfer.dischargeProof _ _ _ (id (id reps)) _ q26 q263 :) :);
        (Transfer.dischargeProof _ _ _ (id (@inferInstance _ q12)) _ (Transfer.tr_fact (IsHFinite Dot) _ q21) q265 :) :); (Transfer.discharge _ _ Block _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) q267 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q269 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q271 :)
      exact Transfer.doneClose _ _ q273); clear j p; intro capture capture j capture capture capture capture); rintro ⟨i,x⟩
  simp
  by_cases e : i = j
  · simp [e]
  · left
    refine ⟨by omega,fun h => e ?_⟩
    exact (Equiv.swap _ j).injective (h.symm.trans (Equiv.swap_apply_right ..).symm)

theorem card_bound (s : HFinset Dot) :
    (HFinset.card s : ℝˢ) ≤ repeats * (2 * (N : ℝˢ)) := by
  (suffices q0 : ∀ (capture capture_1 : ℕ) (s : Finset (Fin capture × Bool × Fin capture_1)), Nat.cast (Finset.card s) ≤ Nat.cast capture * HMul.hMul (α := ℝ) (Nat.cast (nat_lit 2)) (Nat.cast capture_1) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q6 := GermKit.U.standard Type
      have q22 := @hnatCast._proof_1 ℝ Real.instNatCast (HFinset.card s)
      have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q35 : (Hy ℝ) := 2 * hnatCast N
      have q36 := @instMulHy._proof_1 ℝ Real.instMul (hnatCast repeats) q35
      have q40 := @instMulHy._proof_1 ℝ Real.instMul 2 (hnatCast N)
      have q57 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type Bool) :); have q55 := (fun
        (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (QN 509700000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Block _ (fun i => Fin (q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q53 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (QN 506000000) q4) =>
        have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q4 i)) q10 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin
        (q4 i)) q9 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Dot _ (fun i => Fin (q2 i) × Bool × Fin (q4 i))
        (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q17 :); have q52 := (fun (q19 : Reidx q1) (q20 : (i : ShelfModel.Sample) → Finset (Fin (q2 (q19.run i)) × Bool × Fin (q4
        (q19.run i)))) (q21 : Rep q19.stage s q20) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Block _ (fun i => Fin (q2 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q2 q3 q19))) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool)
        (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage Type Bool) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bank _ (fun i => Fin (q4 (q19.run i))) q24 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q19.stage) (@Rep.reidx q1 _ _ _ q4 q5 q19))) :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q25 :);
        have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Pairing _ (fun i => Bool × Fin (q4 (q19.run i))) q23 q26 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q27 :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Dot _ (fun i => Fin (q2 (q19.run i)) × Bool × Fin (q4 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset Dot) _ s _ q20 q29 q21 :); have q31 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 Dot s) _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card s) _ (fun i =>
        Finset.card (q20 i)) (@Transfer.Prog.models_empty q19.stage) q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (HFinset.card s)) _ (fun i => Nat.cast (Finset.card (q20 i)))
        (@Transfer.Prog.models_empty q19.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q32) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ repeats _ (fun i => q2 (q19.run i)) (@Transfer.Prog.models_empty q19.stage)
        (Rep.reidx q3 q19) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast repeats) _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast repeats) _ (fun i => Nat.cast
        (q2 (q19.run i))) (@Transfer.Prog.models_empty q19.stage) q38 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q19.stage) (@Transfer.tr_std q19.stage ℝ
        (Nat.cast 2)) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ N _ (fun i => q4 (q19.run i)) (@Transfer.Prog.models_empty q19.stage) (Rep.reidx q5 q19) :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hnatCast._proof_1 ℝ Real.instNatCast N) _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast N) _ (fun i => Nat.cast (q4 (q19.run i))) q41 q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ q35 _ (fun i => Nat.cast 2 * Nat.cast (q4 (q19.run i))) q39 (Transfer.Prog.rep_read _ _ _ _ _ q40 _ q44) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast repeats * q35) _ (fun i =>
        Nat.cast (q2 (q19.run i)) * (Nat.cast 2 * Nat.cast (q4 (q19.run i)))) q33 (Transfer.Prog.rep_read _ _ _ _ _ q36 _ q45) :); have q47 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q46 :); have q50 := (fun
        (q48 : ShelfModel.Sample) => q0 (q2 (q19.run q48)) (q4 (q19.run q48)) (q20 q48) :); (Transfer.doneBase q19.stage _ (Transfer.finish _ _ q47 q50) :) :); (Transfer.discharge _ _ (HFinset Dot) _ _ q18 q52 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q55 :)
      exact Transfer.doneClose _ _ q57); clear s; intro capture capture s); simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ s)

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

local instance : G.Small Block := Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1 _ _ _
                                                        let q2 : (Hy ℝ) := hnatCast repeats
                                                        have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 510000000 rfl
                                                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                        let q6 := Q 509700000
                                                        let q7 := Tropic.Step.one q5
                                                        have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                                                        have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                        have q10 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                              (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 0 q7 9 rfl rfl
                                                        have q11 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Scale.v G) q6) _ (Tropic.Mag.ofOne _ _ _ q10)
                                                        have q12 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                              (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                                                        have q13 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                        have q14 := Tropic.Mag.marked _ _ _ _ _ q12 (Tropic.Mag.rightMark _ _ _ _ q13)
                                                        have q17 := fun (q15 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _))
                                                          (Tropic.Step.of_zero q5 q6 true q15)
                                                        let q18 := Tropic.Step.two q5
                                                        have q19 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                              (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 3 q6 9 rfl rfl
                                                        have q20 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Scale.v G) q6)
                                                        have q21 := Tropic.Mag.weak _ _ _ q18 _ _ q19 _ _ q12 (Tropic.Step.cost_lb q5 q6) q17 q20
                                                        have q23 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                              (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                                                        have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                                                        have q34 := Tropic.spot_intro q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6))
                                                                                              (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) 1 q2 9 rfl rfl
                                                        have q35 := Tropic.checked q5 ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3
                                                          (fun h => q6) (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                                                        have q38 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509700000)) q27 :);
                                                          (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q22 : ¬Tropic.Cmp q5 q18 q2 q6) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :);
                                                          have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 _ _ q2 _ (@Tropic.Lin.radd q5 _ _ _ (@Tropic.spot_intro q5 _ 5 _ 9 rfl rfl) q6 _ q19 q2 _
                                                          (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5
                                                          ({ base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6)
                                                          (Tropic.fork q5 4 (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }) true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 _ _ 9 rfl rfl) q29 :) :);
                                                          have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 1 q2 9 rfl rfl) _ _ q19 (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) q20 :);
                                                          have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q11 _ q14) _ (Tropic.Mag.plus _ _ _ _ q21 _ q32) :);
                                                          have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _ q10 _ _ q34 q1 q9 _ q33 q35 :); have q37 := (Tropic.Mag.joinOut _ _ _ _ q36 (@Tropic.Mag.forceOut q5 _ _ q6 q7 _ q10 _ _
                                                          (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 4 _ 9 rfl rfl) q7 _ q10 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                                                          (@Tropic.Mag.leftMark q5 _ _ q6 q13)) (@Tropic.checked q5 _ _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q37 :)
                                                        exact Classical.byContradiction q38))

variable (Z : (room T pos).Ray) (fixed : ∀ p, Z.pull p = Z) (m : Z.Mild (nGoal G))
include fixed m

theorem silent_step (i : Block) :
    Z.pair (z.X full) ≤ₐ[rich G] Z.pair (z.pool (queue (hval i+1))) -
      Z.pair (z.pool (queue (hval i))) := by
  obtain ⟨p,r⟩ := append i
  have a := (z.skew r).near
  rw [z.none, Ray.plus_zero] at a
  have h : Z.Mild (rich G) := by (set_option backward.isDefEq.respectTransparency false in
                                  rename_i qi1 qi2 qi3 qi4
                                  let q2 := Q 506000000
                                  have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                  let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                  let q6 := Tropic.Step.one q5
                                  have q7 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509999900 rfl
                                  have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q2 (Q 509999900) q6) (@Iff.refl _) (Q_gap q7)
                                  let q9 := Scale.v locTier
                                  have q10 := Tropic.Step.cmp_link q5 q9 (Q 509999900) q6 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                  have q11 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                  have q12 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 509999900) (Q 510000000) q6) (@Iff.refl _) (Q_gap q11)
                                  let q13 := Scale.R.val (Scale.res G q2)
                                  let q14 := q2 - q13
                                  let q15 := Tropic.Step.cost q5 q13
                                  let q16 := Tropic.Step.cost q5 q9
                                  let q17 := Scale.R.val (Scale.res G q9)
                                  have q18 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                  let q19 := Tropic.Op.sub q5 2 q9
                                  let q20 := q9 - q17
                                  let q21 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q6) (Tropic.fork q5 2 (fun h => q15) fun h => q13))
                                                                     (Tropic.fork q5 5 (Tropic.fork q5 4 (fun h => Q 510000000) fun h => q2) (Tropic.fork q5 6 (fun h => Tropic.Step.cost q5 q2) fun h => Q 509999900))) (Tropic.fork q5 11
                                    (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 (Q 509999900)) fun h => q16) (Tropic.fork q5 10 (fun h => Tropic.Step.cost q5 q17) fun h => q17)) (Tropic.fork q5 13 (Tropic.fork q5 12
                                    (fun h => q9) fun h => q19) (Tropic.fork q5 14 (fun h => Scale.R.val (Ray.energy Z)) (Tropic.fork q5 15 (fun h => q20) fun h => 2)))) }
                                  have q22 := Tropic.spot_intro q5 q21 4 (Q 510000000) 15 rfl rfl
                                  have q23 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G)) q2)
                                  have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                  have q25 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) q24
                                  have q26 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                    (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) 15 rfl rfl
                                  have q27 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q22 q12 q10 _ q25 q26
                                  have q30 := fun (q28 : Tropic.Good q5 false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good q5 true true q2) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))
                                    (Tropic.Step.of_zero q5 q2 true q28)
                                  let q31 := Tropic.Step.two q5
                                  have q32 := Tropic.spot_intro q5 q21 6 (Tropic.Step.cost q5 q2) 15 rfl rfl
                                  have q33 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G)) q2)
                                  have q34 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) _ _ q32 (Tropic.Step.cost_lb q5 q2) q30 q33
                                  have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q2 _ (@Tropic.spot_intro q5 q21 6 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q2 q23)) _ q34
                                  have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl))) _ q35
                                  have q38 := Tropic.spot_intro q5 q21 7 (Q 509999900) 15 rfl rfl
                                  have q39 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q21 _ _ (@Tropic.Mag.ofOne q5 q21 _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.marked q5 q21 _ _ _
                                    (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl) (@Tropic.Mag.leftMark q5 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23))) _ (@Tropic.Mag.weak q5 q21 _ q31 _ _ q38 _ _ (@Tropic.spot_intro q5 q21 8 _ 15 rfl rfl)
                                    (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q8) q33))
                                  have q40 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q38 q8 q10 _ q39 (@Tropic.checked q5 q21 _ 15 rfl rfl)
                                  have q42 := fun (q3 : ¬Tropic.Cmp q5 (Scale.v G) q2 q6) => have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) q3 q10 _ q36
                                    (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q41 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q27 q37) q40 :); (Tropic.Mag.finish _ _ q41 :)
                                  have q43 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q42)
                                  have q44 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q14) (@Iff.refl _) q43
                                  have q46 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q14 _ (@Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q2 _
                                    (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 q13)))
                                  have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q21 15 q20 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 11 q17 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) (Tropic.Op.subRow q5 q9 q17)
                                  have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl)
                                    (@Tropic.Op.subRow q5 _ q9)))
                                  have q53 := fun (q51 : ¬Tropic.Good q5 true false q6) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q51)
                                  have q54 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (Classical.byContradiction q53)
                                  have q55 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q54 2
                                  have q56 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q50) _ q55
                                  have q60 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Q 509999900) (Scale.v G))
                                  have q61 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rightMark _ _ _ _ q60)
                                  have q62 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q22 q12 q10 _ q61 q26
                                  have q64 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q21 q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl)
                                    (@Tropic.Op.subRow q5 _ q9)))
                                  have q66 := @Iff.mp _ (Tropic.Good q5 true true q19) (Tropic.Op.leSub q5 2 q9) (Scale.two_le (QS 509999900))
                                  have q67 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q66
                                  have q70 := fun (q63 : ¬Tropic.Promo q5 true q6 q9) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) q63 :); have q68 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q65 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))) q67 :);
                                    (Tropic.Lin.finish q5 q21 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                       (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 15 13))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q68) 1 (@Tropic.checked q5 q21 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                                  have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                                  have q72 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q31 _ _ q71 q10)
                                    (@Tropic.Mag.leftMark q5 _ _ _ q60)
                                  have q75 := fun (q59 : ¬Tropic.Cmp q5 (Scale.v G) q9 q6) => have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) q59 q10 _ q72 (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q62 q73) :)
                                  have q76 := Tropic.Op.impApp _ _ (@Scale.res_approx G q9) (Classical.byContradiction q75)
                                  have q77 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q6 q20) (@Iff.refl _) q76
                                  have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.rscale q5 q21 _ _ (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) 1 2
                                    (@Tropic.Op.castRow q5 2))) _ (@Tropic.Lin.rzNeg q5 q21 _ (@Tropic.Lin.radd q5 q21 q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) _ _
                                    (@Tropic.spot_intro q5 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q9)))
                                  have q81 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl)
                                  have q82 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q81)
                                  have q86 := fun (q84 : Tropic.Good q5 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q84)
                                  have q91 := fun (q83 : Tropic.Cmp q5 q31 q16 q6) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q83 q86
                                    (Tropic.Mag.twoMark q5 q2) :); have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q82 _ q87) (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                                    have q89 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q88 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q38 q8 q10 _ q89 (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
                                  have q92 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q91) q86 (Tropic.Mag.twoMark q5 q2)
                                  have q98 := fun (q80 : Tropic.Cmp q5 q31 q9 q6) => have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q80
                                    (Tropic.Step.cmp_link _ q31 _ _ q71 q10) (Tropic.Mag.twoMark q5 q2) :); have q94 := (Tropic.Mag.plus _ _ _ _ q82 _ (Tropic.Mag.plus _ _ _ _ q92 _ q93) :); have q95 := (Tropic.Mag.forceMark _ _ _ _ _
                                    (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ q94 (@Tropic.checked q5 q21 _ 15 rfl rfl) :); have q96 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.right _ _
                                    (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q38 q8 q10 _ q96 (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                                    (Tropic.Mag.finish _ _ q97 :)
                                  have q99 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q98
                                  have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q99 2
                                  have q104 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q70)
                                  have q106 := fun (q78 : ¬Tropic.Cmp q5 q31 q9 q19) => have q101 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q78 :); have q102 := (Tropic.Lin.plus _ _ _ _ _ q100
                                    (Tropic.Pack.spot (Nat.pow 15 13)) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q79) _ q102 :);
                                    (Tropic.Lin.finish q5 q21 true q9 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 13)))) q103 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) q104 :)
                                  have q107 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_link _ q31 _ _ q71 q10)
                                  have q109 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q81)
                                  have q110 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl)
                                  have q111 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) (Tropic.Step.cost_ub _ _ q91) q86 (Tropic.Mag.twoMark q5 (Scale.v G))
                                  have q115 := fun (q58 : Tropic.Promo q5 true q19 q20) => have q108 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q58) q107 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _
                                    (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q31 q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) (Classical.byContradiction q106)
                                    (Tropic.Step.cmp_link _ q31 _ _ q71 q10) (Tropic.Mag.twoMark q5 (Scale.v G))) _ (@Tropic.Mag.weak q5 q21 _ q31 q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q20 _
                                    (Tropic.spot_intro q5 q21 15 q20 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q58) q107 (Tropic.Mag.twoMark q5 (Scale.v G)))) :); have q113 := (Tropic.Mag.plus _ _ _ _
                                    (Tropic.Mag.plus _ _ _ _ q109 _ q110) _ q112 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 15 q20 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q77 q108 _ q113
                                    (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q114 :)
                                  have q116 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 15 q20 15 rfl rfl) q115
                                  have q120 := fun (q118 : Tropic.Good q5 true false q19) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) (Tropic.Step.cmp_link _ q31 _ _ q71 q10) (Tropic.Step.sign_zero _ _ q118 q66)
                                  have q122 := fun (q48 : ¬Tropic.Promo q5 true q19 q17) => have q57 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 11 q17 15 rfl rfl) q48 :); have q117 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q57 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q116 :);
                                    (Tropic.Lin.finish q5 q21 true q19 false (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                       (Tropic.Pack.spot (Nat.pow 15 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13))
                                       (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q117) 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) q120 :)
                                  have q123 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q122)
                                  have q124 := Tropic.spot_intro q5 q21 10 (Tropic.Step.cost q5 q17) 15 rfl rfl
                                  have q125 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q2 q17)
                                  have q126 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 11 q17 15 rfl rfl) _ _ q124 (Tropic.Step.cost_lb q5 q17) (Tropic.Step.cmp_link _ q31 _ _ q123 q107) q125
                                  have q127 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q21 _ q17 _ (@Tropic.spot_intro q5 q21 10 _ 15 rfl rfl) (@Tropic.Mag.rightMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _))) _ q126
                                  have q128 := Tropic.Mag.plus _ _ _ _ q127 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q31 q16 _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl)
                                    (Tropic.Step.cost_ub _ _ q91) q86 q125) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q31 q9 _ (Tropic.spot_intro q5 q21 12 q9 15 rfl rfl) q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl)
                                    (Classical.byContradiction q106) (Tropic.Step.cmp_link _ q31 _ _ q71 q10) q125) _ (@Tropic.Mag.weak q5 q21 _ q31 q19 _ (Tropic.spot_intro q5 q21 13 q19 15 rfl rfl) q17 _
                                    (Tropic.spot_intro q5 q21 11 q17 15 rfl rfl) q123 q107 q125)))
                                  have q129 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 9 q16 15 rfl rfl) _ q128 (@Tropic.checked q5 q21 _ 15 rfl rfl)
                                  have q130 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8) q129
                                  have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q38 q8 q10 _ q130 (@Tropic.checked q5 q21 _ 15 rfl rfl)
                                  have q132 := Tropic.spot_intro q5 q21 14 (Scale.R.val (Ray.energy Z)) 15 rfl rfl
                                  have q136 := Tropic.Mag.ofUnit _ _ q31 _ (Tropic.Mag.negUnit _ _ _ q81)
                                  have q139 := fun (q137 : Tropic.Good q5 false false q15) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q137)
                                  have q148 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                                  have q151 := fun (q146 : Tropic.Promo q5 true q2 q14) => have q147 := (Tropic.Step.cmp_link _ q31 _ _ (Tropic.Step.promo_cmp _ _ _ _ q146) q30 :); have q149 := (Tropic.Mag.weak _ _ _ q31 _ _
                                    (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q146) q30 (Tropic.Mag.twoMark q5 (Scale.v G)) :);
                                    have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q44 q147 _ (Tropic.Mag.plus _ _ _ _ q148 _ q149)
                                    (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :)
                                  have q152 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) q151
                                  have q156 := fun (q144 : ¬Tropic.Promo q5 true q2 q13) => have q145 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q144 :); have q153 := (Tropic.Lin.plus _ _ _ _
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q21 _ q2 _
                                    (@Tropic.Lin.radd q5 q21 q14 _ (@Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl)
                                    (@Tropic.Op.subRow q5 q2 q13))) _ q153 :); (Tropic.Lin.finish q5 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) q154 0 (@Tropic.checked q5 q21 _ 15 rfl rfl)
                                                                                  (@Iff.mp _ _ (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Q_large _))) :)
                                  have q157 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q156)
                                  have q158 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) (Tropic.Step.cost_lb q5 q13) (Tropic.Step.cmp_link _ q31 _ _ q157 q30)
                                    (Tropic.Mag.rootMark q5 q31)
                                  have q159 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q157 q30 (Tropic.Mag.rootMark q5 q31)
                                  have q161 := @Iff.mp _ (¬Tropic.Cmp q5 q31 q2 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                  have q162 := Tropic.checked q5 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                    (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))))) 15 rfl rfl
                                  have q164 := fun (q135 : Tropic.Cmp q5 q31 q15 q6) => have q140 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q135 q139
                                    (Tropic.Mag.rootMark q5 q31) :); have q141 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q136 _ q140) (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                                    have q142 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) q141 :); have q143 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q31 _ q81) _ q142 :);
                                    have q160 := (Tropic.Mag.plus _ _ _ _ q143 _ (Tropic.Mag.plus _ _ _ _ q158 _ q159) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _
                                    (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) q161 q10 _ q160 q162 :); (Tropic.Mag.finish _ _ q163 :)
                                  have q165 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) _ _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q164) q139 q125
                                  have q166 := Tropic.Mag.plus _ _ _ _ q165 _ (@Tropic.Mag.marked q5 q21 _ q2 _ q32 (@Tropic.Mag.leftMark q5 _ q2 q17 (@Tropic.Mag.rootMark q5 _)))
                                  have q169 := @Iff.mp _ (Tropic.Cmp q5 q13 (Scale.R.val (Ray.energy Z)) q6) (@RTrop.grow G (nGoal G) (Ray.energy Z) 1) m
                                  have q177 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q156)
                                  have q183 := fun (q1 : ¬Ray.Mild (rich G) Z) => have q134 := (fun (q133 : Tropic.Cmp q5 q17 (Scale.R.val (Ray.energy Z)) q6) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q133) :); have q173 := (fun
                                    (q47 : Tropic.Cmp q5 q31 q13 q2) => have q167 := (Tropic.Mag.plus _ _ _ _ q166 _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q31 q2 _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) _ _ q32
                                    (Tropic.Step.cost_lb q5 q2) q30 q125) _ (@Tropic.Mag.weak q5 q21 _ q31 q13 _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) q47
                                    (Tropic.Step.cmp_link _ q31 _ _ q157 q30) q125)) :); have q168 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) _ q167 (@Tropic.checked q5 q21 _ 15 rfl rfl) :);
                                    have q170 := (Tropic.Mag.weak _ _ _ _ _ _ q132 _ _ (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) q169 (Tropic.Step.cmp_z _ _ _ _ q134) q168 :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                    (Tropic.spot_intro q5 q21 1 q6 15 rfl rfl) _ _ q132 q134 q10 _ q170 (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q171) :) :);
                                    have q174 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q21 5 q2 15 rfl rfl) q173 :); have q179 := (fun (q45 : ¬Tropic.Promo q5 false q13 q14) =>
                                    have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) q45 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q174
                                    (Tropic.Pack.spot (Nat.pow 15 0)) q175 :); (Tropic.Lin.finish q5 q21 true q13 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q176) 0 (@Tropic.checked q5 q21 _ 15 rfl rfl) q177 :) :);
                                    have q180 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q179) :); have q181 := (Tropic.Step.cmp_link _ q31 _ _ q180 (Tropic.Step.cmp_link _ q31 _ _ q157 q30) :);
                                    have q182 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q44 q181 _ (@Tropic.Mag.plus q5 q21 _ _
                                    (@Tropic.Mag.plus q5 q21 _ _ q109 _ (@Tropic.Mag.scaleLB q5 q21 _ q13 _ (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl))) _ (@Tropic.Mag.plus q5 q21 _ _ (@Tropic.Mag.weak q5 q21 _ q31 q15 _
                                    (Tropic.spot_intro q5 q21 2 q15 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) (Tropic.Step.cost_ub _ _ q164) q139 (Tropic.Mag.twoMark q5 (Scale.v G))) _
                                    (@Tropic.Mag.weak q5 q21 _ q31 q13 _ (Tropic.spot_intro q5 q21 3 q13 15 rfl rfl) q14 _ (Tropic.spot_intro q5 q21 0 q14 15 rfl rfl) q180 (Tropic.Step.cmp_link _ q31 _ _ q157 q30) (Tropic.Mag.twoMark q5
                                    (Scale.v G))))) (@Tropic.checked q5 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q182 :)
                                  exact Classical.byContradiction q183)
  obtain ⟨g,b⟩ := z.perm p (ink full)
  have c := b.pair_r h
  have d := Z.pull_pair g (z.pool (himage p (ink full)))
  rw [fixed] at d; rw [d] at c
  unfold X
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := Ray.pair Z (z.pool (ink full))
   let q3 := Ray.pair Z (z.pool (queue (hval i + 1)))
   let q4 := q3 - Ray.pair Z (z.pool (queue (hval i)))
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := q2 - q4
   let q9 := max q8 0
   let q10 := Tropic.Op.sub q7 q9 (Tropic.Step.zero q7)
   have q11 := Tropic.Op.subRow q7 q3 (Ray.pair Z (z.pool (queue (hval i))))
   let q12 : (Tropic.Basis q7) := { base := 31, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Ray.pair Z (z.pool (himage p (ink full))) - q2) fun h => Tropic.Step.one q7) (Tropic.fork q7 2 (fun h =>
                                      q9) fun h => q10)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q4) fun h => Ray.pair Z (z.pool (queue (hval i)))) (Tropic.fork q7 6 (fun h => q3) fun h => q8))) (Tropic.fork q7 11 (Tropic.fork q7 9
     (Tropic.fork q7 8 (fun h => q2) fun h => Tropic.Op.sub q7 q9 q8) (Tropic.fork q7 10 (fun h => Tropic.Step.zero q7) fun h => Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full))) - q3)) (Tropic.fork q7 13
     (Tropic.fork q7 12 (fun h => Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full)))) fun h => Ray.pair Z (z.pool (himage p (ink full)))) (Tropic.fork q7 14 (fun h => Ray.pair Z (z.pool (queue (hval i))) + Ray.pair Z
     (z.pool (himage p (ink full)))) fun h => Tropic.Op.sub q7 (Ray.pair Z (z.pool (queue (hval i))) + Ray.pair Z (z.pool (himage p (ink full)))) (Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full))))))) }
   have q13 := Tropic.spot_intro q7 q12 5 (Ray.pair Z (z.pool (queue (hval i)))) 31 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 4 q4 31 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro q7 q12 6 q3 31 rfl rfl) q11
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 7 q8 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 4 q4 31 rfl rfl) _ _ (Tropic.spot_intro q7 q12 8 q2 31 rfl rfl) (Tropic.Op.subRow q7 q2 q4)
   have q16 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q15)
   have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 9 _ 31 rfl rfl) q8 _ (Tropic.spot_intro q7 q12 7 q8 31 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 q8)) _
     (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (@Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 10 _ 31 rfl rfl) q9 _ (@Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 11 _ 31 rfl rfl) q3 _ (Tropic.spot_intro q7 q12 6 q3 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 12 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ q3)) _
     (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) q2 _ (Tropic.spot_intro q7 q12 8 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 13 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ q2)))
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ q13 _ _ (@Tropic.spot_intro q7 q12 13 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 14 _ 31 rfl rfl) rfl)) _ (@Tropic.Lin.radd q7 q12 _ _
     (@Tropic.spot_intro q7 q12 15 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 14 _ 31 rfl rfl) (@Tropic.Op.subRow q7 _ _))
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q21 := Tropic.spot_intro q7 q12 10 (Tropic.Step.zero q7) 31 rfl rfl
   have q22 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) (Tropic.Step.zero q7))
   let q25 := Tropic.Step.two q7
   have q26 := Tropic.Lin.ofZero _ _ false q9 _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q10 _ (@Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ q21 q9 _ (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (@Tropic.Op.subRow q7 q9 _)))
   have q28 := Tropic.Lin.ofGood _ _ false q9 false _ _ q21 rfl
   have q43 := Tropic.spot_intro q7 q12 1 (Tropic.Step.one q7) 31 rfl rfl
   have q44 := Tropic.Mag.rootMark q7 (Scale.res G (Scale.v locTier))
   have q51 := Tropic.spot_intro q7 q12 15 (Tropic.Op.sub q7 (Ray.pair Z (z.pool (queue (hval i))) + Ray.pair Z (z.pool (himage p (ink full)))) (Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full))))) 31 rfl rfl
   have q52 := @Ray.super G κ C (room T pos) Z (z.pool (queue (hval i))) (z.pool (himage p (ink full)))
   have q53 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Ray.pair Z (z.pool (queue (hval i))) + Ray.pair Z (z.pool (himage p (ink full)))) (Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full))))))
     (@Tropic.Op.leSub q7 _ _) q52
   have q65 := Tropic.spot_intro q7 q12 0 (Ray.pair Z (z.pool (himage p (ink full))) - q2) 31 rfl rfl
   have q66 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.res G (Scale.v locTier)) (Tropic.Step.one q7) (Ray.pair Z (z.pool (himage p (ink full))) - q2)) (@Iff.refl _) c
   have q67 := Tropic.checked q7 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))))))) 31 rfl rfl
   have q69 := fun (q1 : ¬AlmostLE (rich G) q2 q4) => have q31 := (fun (q30 : ¬Tropic.Cmp q7 (Scale.res G (Scale.v locTier)) (Tropic.Step.one q7) q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q30) :); have q32 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q31) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) c)) :); have q34 := (fun (q24 : ¬Tropic.Cmp q7 q25 q9 q10) => have q27 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) q24 :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 10)) q28 (Tropic.Pack.spot (Nat.pow 31 3)) q27 :); (Tropic.Lin.finish q7 q12 false q9 false (Tropic.Pack.spot
     (Nat.pow 31 2)) (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q29) 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q32 :) :); have q37 := (fun
     (q23 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q9 q8)) => have q35 := (Tropic.Op.maxComp q7 q8 (Tropic.Step.zero q7) q23 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 q35 :) :);
     have q38 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q37) :); have q39 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q7 q12 9 _ 31 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 10)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q20) _ q40 :);
     have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) (Classical.byContradiction q31) (@Tropic.Step.cmp_z q7 _ _ _ (@Iff.mp _ _ (@Iff.refl _) c)) q44 :); have q48 := (fun
     (q42 : Tropic.Promo q7 true q10 (Ray.pair Z (z.pool (queue (hval i)) + z.pool (himage p (ink full))) - q3)) => have q46 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q7 q12 _ _ (@Tropic.Mag.weak q7 q12 _ q25 q9 _
     (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) q10 _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q12 _ q25 q10 _
     (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _ (@Tropic.spot_intro q7 q12 11 _ 31 rfl rfl) (@Tropic.Step.promo_cmp q7 q10 _ _ q42) (@Tropic.Step.cmp_link q7 q25 q9 q10 (Classical.byContradiction q34) q32)
     (@Tropic.Mag.twoMark q7 _))) :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 11 _ 31 rfl rfl) _ _ q43 (@Iff.mp _ _ (@Iff.refl _) (@Ray.Near.pair_r G κ C _ _ _ Z _ a h)) (@Tropic.Step.cmp_link q7 q25 q10 _
     (@Tropic.Step.promo_cmp q7 q10 _ _ q42) (@Tropic.Step.cmp_link q7 q25 q9 q10 (Classical.byContradiction q34) q32)) _ q46 (@Tropic.checked q7 q12 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
     have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 11 _ 31 rfl rfl) q48 :); have q59 := (fun (q56 : Tropic.Good q7 true true q10) => have q57 := (Tropic.Step.sign_zero _ q10 (Tropic.Op.maxY q7 q8
     (Tropic.Step.zero q7)) q56 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q34) q32 q57 :) :); have q61 := (fun (q5 : ¬Tropic.Promo q7 false q10 (Ray.pair Z (z.pool (himage p (ink full))) - q2)) =>
     have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) q5 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q50 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))
     (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q51 q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q49 _ q54 :); (Tropic.Lin.finish q7 q12 true q10 true (Tropic.Pack.spot (Nat.pow 31 3))
     (@Tropic.spot_intro q7 _ 3 q10 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.Pack.spot
     (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q55) 0 (@Tropic.checked q7 q12 _ 31 rfl rfl) q59 :) :); have q62 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q61) :); have q63 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q34) q32 :); have q64 := (Tropic.Mag.plus _ _ _ _ q45 _ (@Tropic.Mag.plus q7 q12 _ _ (@Tropic.Mag.weak q7 q12 _ q25 q9 _ (Tropic.spot_intro q7 q12 2 q9 31 rfl rfl) q10 _
     (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) (Classical.byContradiction q34) q32 (@Tropic.Mag.twoMark q7 _)) _ (@Tropic.Mag.weak q7 q12 _ q25 q10 _ (Tropic.spot_intro q7 q12 3 q10 31 rfl rfl) _ _
     (@Tropic.spot_intro q7 q12 0 _ 31 rfl rfl) q62 q63 (@Tropic.Mag.twoMark q7 _))) :); have q68 := (Tropic.Mag.forceOut _ _ _ _ _ _ q65 _ _ q43 q66 (Tropic.Step.cmp_link _ q25 _ _ q62 q63) _ q64 q67 :); (Tropic.Mag.finish _ _ q68 :)
   exact Classical.byContradiction q69)

set_option maxHeartbeats 4000000 in
theorem silent : Z.pair (z.X full) ≤ₐ[ruby G] 0 := by
  have h : G.res (hcard Block) * Z.pair (z.X full)
      ≤ₐ[rich G] Z.pair (z.pool (queue repeats)) - Z.pair (z.pool (queue 0)) := by
    rw [← Scale.sum_const, ← (show Legal (fun j => Z.pair (z.pool (queue j))) by exact fun (I : Probe) => plot_fun fun (J : Probe) (r : NSA.Obj.El (↑J ⟶ᵢ ↑I)) (x : NSA.Obj.El ↑J → NSA.Obj.El (NSA.fixed ℕ)) (a : Plot x) => Plot.app (Plot.app
                                                                                   (Ray.legal_pair J) (legal_auto Z J)) (Plot.app (z.legal_pool J)
      (Transfer.Prog.plot_read { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) => Finset
      (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) => Set.Finite.toFinset ((fun
      (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) => Set.Finite.subset Set.finite_univ (Set.subset_univ {w : Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2 | ↑w.1 < ρ.1.2})) ρ))
      (Transfer.Prog.plot_assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun
      (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (NSA.fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
      (NSA.fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)) J) ‹Plot x›))))).sum_step]
    have sm : G.res (hcard Block) ≼ₐ[rich G] 1 := by (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1 _ _ _
                                                      let q2 : (Hy ℝ) := hnatCast (hcard Block)
                                                      let q3 := Scale.v locTier
                                                      have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                      let q7 := Tropic.Step.one q6
                                                      have q8 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 509999900 rfl
                                                      let q9 := Q 509700000
                                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q6 q9 (Q 509999900) q7) (@Iff.refl _) (Q_gap q8)
                                                      have q11 := Tropic.Step.cmp_link q6 q3 (Q 509999900) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                      have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
                                                      have q13 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999900) (Q 510000000) q7) (@Iff.refl _) (Q_gap q12)
                                                      let q14 := Scale.R.val (Scale.res G q3)
                                                      let q15 := q3 - q14
                                                      let q16 := Tropic.Step.cost q6 q3
                                                      have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q18 := Tropic.Op.sub q6 2 q3
                                                      let q19 := Scale.R.val (Scale.res G q2)
                                                      let q20 := q2 - q19
                                                      let q21 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 8 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q15) fun h => q7) (Tropic.fork q6 2 (fun h => q16)
                                                                                         fun h => q3)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q18) fun h => Q 510000000) (Tropic.fork q6 6 (fun h => Q 509999900) (Tropic.fork q6 7
                                                                                         (fun h => q14) fun h => 2)))) (Tropic.fork q6 13 (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q14) fun h => q19)
                                                        (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q9) (Tropic.fork q6 12 (fun h => q9) fun h => q20))) (Tropic.fork q6 15 (Tropic.fork q6 14 (fun h => q2) fun h => Tropic.Op.sub q6 q2
                                                        (hnatCast repeats)) (Tropic.fork q6 16 (fun h => hnatCast repeats) (Tropic.fork q6 17 (fun h => Tropic.Op.sub q6 (hnatCast repeats) q9) fun h => Tropic.Step.cost q6 (Q 509999900))))) }
                                                      have q22 := Tropic.spot_intro q6 q21 5 (Q 510000000) 15 rfl rfl
                                                      have q23 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Q 509999900) (Scale.v G))
                                                      have q24 := Tropic.Mag.weak _ _ _ _ _ _ q22 _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q23)
                                                      have q25 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) 15 rfl rfl
                                                      have q26 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q22 q13 q11 _ q24 q25
                                                      let q28 := Tropic.Step.two q6
                                                      have q29 := Tropic.spot_intro q6 q21 6 (Q 509999900) 15 rfl rfl
                                                      have q30 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl)
                                                      have q31 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q30)
                                                      have q34 := fun (q32 : Tropic.Good q6 false false q16) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q32)
                                                      have q39 := fun (q27 : Tropic.Cmp q6 q28 q16 q7) => have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q27 q34 (Tropic.Mag.twoMark q6 q9) :); have q36 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _
                                                        (Tropic.Mag.plus _ _ _ _ q31 _ q35) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl)
                                                        (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q36 :); have q38 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q37
                                                        (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q38 :)
                                                      have q40 := Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.cost_ub _ _ q39) q34
                                                      have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.left _ _ (@QS_cmp _)) q40
                                                        (@Tropic.Mag.leftMark q6 _ _ _ q23)
                                                      have q44 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v G) q3 q7) => have q42 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q4 q11 _ q41 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q26 q42) :)
                                                      have q45 := Tropic.Op.impApp _ _ (@Scale.res_approx G q3) (Classical.byContradiction q44)
                                                      have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q15) (@Iff.refl _) q45
                                                      have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                        (Tropic.Op.subRow q6 q3 q14)
                                                      have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) q7 _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q21 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q3 _
                                                        (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                      have q52 := fun (q50 : ¬Tropic.Good q6 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q50)
                                                      have q53 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (Classical.byContradiction q52)
                                                      have q54 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) q53 2
                                                      have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q49) _ q54
                                                      have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.rscale q6 q21 _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) q7 _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q3 _
                                                        (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 8 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q3)))
                                                      have q63 := fun (q59 : Tropic.Cmp q6 q28 q3 q7) => have q60 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ (@Tropic.Mag.plus q6 q21 q9 _ q31 _
                                                        (@Tropic.Mag.plus q6 q21 q9 _ (@Tropic.Mag.weak q6 q21 q9 q28 q16 _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                        (Tropic.Step.cost_ub _ _ q39) q34 (Tropic.Mag.twoMark q6 q9)) _ (@Tropic.Mag.weak q6 q21 q9 q28 q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q7 _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q59 q40 (Tropic.Mag.twoMark q6 q9)))) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q61 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q60 :); have q62 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q61 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q62 :)
                                                      have q64 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q63
                                                      have q65 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q64 2
                                                      have q70 := fun (q57 : ¬Tropic.Cmp q6 q28 q3 q18) => have q66 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q57 :);
                                                        have q67 := (Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.spot (Nat.pow 15 4)) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q58) _ q67 :);
                                                        (Tropic.Lin.finish q6 q21 false q3 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)))) (Tropic.Pack.swap
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) 2) (Tropic.Pack.spot (Nat.pow 15 4)))) q68 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) q40 :)
                                                      have q71 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q40
                                                      have q73 := Tropic.spot_intro q6 q21 9 (Tropic.Step.cost q6 q14) 15 rfl rfl
                                                      have q74 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q9 q14)
                                                      have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (@Tropic.Mag.marked q6 q21 _ q9 _ (@Tropic.spot_intro q6 q21 11 _ 15 rfl rfl) (@Tropic.Mag.leftMark q6 _ q9 q14
                                                        (@Tropic.Mag.rootMark q6 _)))
                                                      have q84 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509700000 rfl
                                                      have q85 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 506000000) q9 q7) (@Iff.refl _) (Q_gap q84)
                                                      have q86 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 11 _ 15 rfl rfl) (Tropic.Step.cost_lb q6 q9)
                                                        (Tropic.Step.cmp_z _ _ _ _ q85) q74
                                                      have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 q20 _ (@Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q19 _
                                                        (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 q19))) _ (@Tropic.Lin.rzPlus q6 q21 _
                                                        (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 15 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _ (@Tropic.spot_intro q6 q21 14 q2 15 rfl rfl)
                                                        (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _
                                                        (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                      have q91 := Tropic.spot_intro q6 q21 11 (Tropic.Step.cost q6 q9) 15 rfl rfl
                                                      have q92 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q9) (Q 509999900))
                                                      have q93 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q92)
                                                      have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (Tropic.Mag.marked _ _ _ _ _ q91 q93)
                                                      have q96 := Tropic.Lin.ofZero _ _ true q2 _ (@Tropic.Lin.rzPlus q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ (@Tropic.spot_intro q6 q21 15 _ 15 rfl rfl) _ _
                                                        (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 _)) _ (@Tropic.Lin.radd q6 q21 _ _
                                                        (@Tropic.spot_intro q6 q21 17 _ 15 rfl rfl) q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                      have q97 := Tropic.spot_intro q6 q21 15 (Tropic.Op.sub q6 q2 (hnatCast repeats)) 15 rfl rfl
                                                      have q98 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                      have q99 := Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q97 q98)
                                                      have q101 := Tropic.spot_intro q6 q21 17 (Tropic.Op.sub q6 (hnatCast repeats) q9) 15 rfl rfl
                                                      have q102 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                      have q106 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ q97 _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) q2 _
                                                        (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ (@Tropic.Lin.rzNeg q6 q21 _ (@Tropic.Lin.radd q6 q21 _ _ q101 q9 _
                                                        (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ (@Tropic.spot_intro q6 q21 16 _ 15 rfl rfl) (@Tropic.Op.subRow q6 _ q9)))
                                                      have q109 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                      have q110 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                      have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q97 q109) (Tropic.Pack.spot (Nat.pow 15 17))
                                                        (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q101 q110)
                                                      have q113 := fun (q105 : ¬Tropic.Cmp q6 q28 q9 q2) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) q105 :);
                                                        have q108 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q106) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))) q107 :);
                                                        (Tropic.Lin.finish q6 q21 true q9 true (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))))
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 17))))
                                                           (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q9) (@And.left _ _ (@Q_large _))) :)
                                                      have q116 := fun (q104 : Tropic.Good q6 true true q2) => have q114 := (Tropic.Step.sign_zero q6 q2 (trop_hnatCast (hcard (HFin repeats))) q104 :);
                                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q85) q114 :)
                                                      have q118 := fun (q95 : ¬Tropic.Cmp q6 q28 q2 q9) => have q100 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) q95 :);
                                                        have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17)))
                                                        (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q101 q102) :); (Tropic.Lin.finish q6 q21 true q2 true (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) (Tropic.Pack.plus
                                                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15)) (Tropic.Pack.spot
                                                                                                            (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                            (Nat.pow 15 17)) (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16))))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap
                                                                                                            (Tropic.Pack.spot (Nat.pow 15 17))))) (Tropic.Lin.plus _ _ _ _ _ q99 _ q103) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) q116 :)
                                                      have q119 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q113) (Tropic.Step.cmp_z _ _ _ _ q85)
                                                      have q120 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v G) q9) (Q 509999900))
                                                      have q121 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Classical.byContradiction q118) q119 q120
                                                      have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q6 q21 _ q28 q9 _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) _ _ q91 (Tropic.Step.cost_lb q6 q9) (Tropic.Step.cmp_z _ _ _ _ q85)
                                                        (@Tropic.Mag.twoMark q6 _)) _ q121
                                                      have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q21 _ _ q30) _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.marked q6 q21 _ _ _ (@Tropic.spot_intro q6 q21 18 _ 15 rfl rfl)
                                                        (@Tropic.Mag.rightMark q6 _ _ _ q92)) _ (@Tropic.Mag.weak q6 q21 _ q28 _ _ q29 _ _ (@Tropic.spot_intro q6 q21 18 _ 15 rfl rfl) (@Tropic.Step.cost_lb q6 _)
                                                        (Tropic.Step.cmp_z _ _ _ _ q10) q120))
                                                      have q125 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q124 (@Tropic.checked q6 q21 _ 15 rfl rfl)
                                                      have q127 := fun (q90 : ¬Tropic.Cmp q6 (Scale.v G) q2 q7) => have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 14 q2 15 rfl rfl) q90 q11 _ (Tropic.Mag.plus _ _ _ _ q94 _ q122) (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q126 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q123 q125) (@Tropic.Mag.forceOut q6 q21 _ _ q7 _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q22 q13 q11 _ (@Tropic.Mag.weak q6 q21 _ _ _ _ q22 q7 _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.leftMark q6 _ _ q9 (Tropic.Mag.leftMark _ _ _ _ q92))) q25) :);
                                                        (Tropic.Mag.finish _ _ q126 :)
                                                      have q128 := Tropic.Op.impApp _ _ (@Scale.res_approx G q2) (Classical.byContradiction q127)
                                                      have q129 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v G) q7 q20) (@Iff.refl _) q128
                                                      have q133 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 13)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 15 10)))))) 15 rfl rfl
                                                      have q139 := Tropic.Lin.ofGood _ _ false q19 true _ _ q101 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ q9) (@QN_cast _))
                                                      have q141 := Tropic.Lin.ofGood _ _ false q19 true _ _ q97 (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q2 _) (@card_fin_cast _))
                                                      have q156 := fun (q153 : Tropic.Good q6 true false q18) => have q154 := (Tropic.Step.sign_zero _ _ q153 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q3) (@Scale.two_le _)) :);
                                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70) q40 q154 :)
                                                      have q160 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q30)
                                                      have q161 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl)
                                                      have q163 := Tropic.checked q6 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))))) 15 rfl rfl
                                                      have q165 := fun (q1 : ¬Grow (rich G) (Scale.res G q2) 1) => have q82 := (fun (q81 : Tropic.Cmp q6 q14 q19 q7) => q1 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q81) :);
                                                        have q131 := (Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q82 q11 :); have q135 := (fun
                                                        (q89 : Tropic.Cmp q6 q28 q19 q20) => have q130 := (Tropic.Step.cmp_link _ _ _ _ q89 (Tropic.Step.cmp_z _ _ _ _ q82) :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q89 (Tropic.Step.cmp_z _ _ _ _ q82) (Tropic.Mag.twoMark q6 (Scale.v G)) :);
                                                        have q134 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q129 q130 _
                                                        (Tropic.Mag.plus _ _ _ _ q131 _ q132) q133 :); (Tropic.Mag.finish _ _ q134 :) :); have q136 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                        (Tropic.spot_intro q6 q21 13 q20 15 rfl rfl) q135 :); have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q19 _ q88) (Tropic.Pack.spot (Nat.pow 15 13)) q136 :);
                                                        have q144 := (fun (q87 : ¬Tropic.Cmp q6 q28 q19 q9) => have q138 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) q87 :);
                                                        have q140 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q138 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))) q139 :);
                                                        have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15))) q141 _ q140 :); (Tropic.Lin.finish q6 q21 false q19 true (Tropic.Pack.spot (Nat.pow 15 10))
                                                        (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 13)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 15 15)) (Tropic.Pack.spot (Nat.pow 15 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 17))
                                                        (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 16)))))) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 17))))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q137 _ q142) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q82) :) :); have q145 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 12 q9 15 rfl rfl) (Classical.byContradiction q144) (Tropic.Step.cmp_z _ _ _ _ q82) q74 :);
                                                        have q146 := (Tropic.Mag.plus _ _ _ _ q83 _ (Tropic.Mag.plus _ _ _ _ q86 _ q145) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _
                                                        (Tropic.spot_intro q6 q21 10 q19 15 rfl rfl) q82 q11 _ q146 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q149 := (fun (q56 : Tropic.Promo q6 true q18 q14) =>
                                                        have q72 := (Tropic.Step.cmp_link _ q28 _ _ (Tropic.Step.promo_cmp _ _ _ _ q56) q71 :); have q75 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) _ _ q73
                                                        (Tropic.Step.cost_lb q6 q14) q72 q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q21 _ q14 _ (@Tropic.spot_intro q6 q21 9 _ 15 rfl rfl)
                                                        (@Tropic.Mag.rightMark q6 _ q9 q14 (@Tropic.Mag.rootMark q6 _))) _ q75 :); have q77 := (Tropic.Mag.plus _ _ _ _ q76 _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q16 _
                                                        (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) (Tropic.Step.cost_ub _ _ q39) q34 q74) _ (@Tropic.Mag.plus q6 q21 _ _
                                                        (@Tropic.Mag.weak q6 q21 _ q28 q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Classical.byContradiction q70) q40 q74) _
                                                        (@Tropic.Mag.weak q6 q21 _ q28 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q14 _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q56) q71 q74))) :);
                                                        have q78 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) _ q77 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); have q79 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10) q78 :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) _ _ q29 q10 q11 _ q79 (@Tropic.checked q6 q21 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q80 q147) :) :);
                                                        have q150 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 7 q14 15 rfl rfl) q149 :); have q158 := (fun (q47 : ¬Tropic.Promo q6 true q18 q15) =>
                                                        have q151 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) q47 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 15 7))) q150 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q151 :); (Tropic.Lin.finish q6 q21 true q18 false (Tropic.Pack.spot (Nat.pow 15 4))
                                                        (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                        (Tropic.Pack.spot (Nat.pow 15 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 8)) 1)
                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q152) 0 (@Tropic.checked q6 q21 _ 15 rfl rfl) q156 :) :);
                                                        have q159 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158) :); have q162 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q160 _ q161) _
                                                        (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q16 _ (Tropic.spot_intro q6 q21 2 q16 15 rfl rfl) q3 _ (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl)
                                                        (Tropic.Step.cost_ub _ _ q39) q34 (Tropic.Mag.twoMark q6 (Scale.v G))) _ (@Tropic.Mag.plus q6 q21 _ _ (@Tropic.Mag.weak q6 q21 _ q28 q3 _
                                                        (Tropic.spot_intro q6 q21 3 q3 15 rfl rfl) q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) (Classical.byContradiction q70) q40 (Tropic.Mag.twoMark q6 (Scale.v G))) _
                                                        (@Tropic.Mag.weak q6 q21 _ q28 q18 _ (Tropic.spot_intro q6 q21 4 q18 15 rfl rfl) q15 _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) q159 q71 (Tropic.Mag.twoMark q6 (Scale.v G))))) :);
                                                        have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q21 0 q15 15 rfl rfl) _ _ (Tropic.spot_intro q6 q21 1 q7 15 rfl rfl) q46
                                                        (Tropic.Step.cmp_link _ q28 _ _ q159 q71) _ q162 q163 :); (Tropic.Mag.finish _ _ q164 :)
                                                      exact Classical.byContradiction q165)
    (suffices q0 : ∀ (i : NSA.Obj.El Block), AlmostLE (rich G) (Ray.pair Z (X z full)) (Ray.pair Z (z.pool (queue (hval i + 1))) - Ray.pair Z (z.pool (queue (hval i)))) from (by
        rename_i qi1 qi2 qi3 qi4
        set_option backward.isDefEq.respectTransparency false in
        have q5 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El Block) (q3 : Plot q2) => @legal_auto _ _ _ (Scale.instAllLegalR G) (Ray.pair Z (X z full)) q1
        have q6 := @legal_fun (NSA.Obj.El Block) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Block) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair Z
          (X z full)) q5
        have q7 := @instSmallBlock _ qi1
        have q8 := @Scale.small_hFinite _ _ q7
        have q9 := @testable_sub _ (HFinset.pred (HFinset.univ Block)) (@Scale.Small.testable _ _ q7)
        have q10 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q9
        have q11 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q7)
        have q12 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Block) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Block))) (fun i => Ray.pair Z (X z full)) q6
        have q24 := @instHFiniteProdObj _ _ (@instHFiniteFixedOfFinite _ Bool.instFinite) (instHFiniteHFin N)
        have q25 := @instHFiniteProdObj _ _ (instHFiniteHFin repeats) q24
        let q26 := GermKit.U.standard Type
        let q47 := Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (NSA.fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (NSA.fixed ℕ) Transfer.Prog.empty (QN 509700000)) (QN 506000000)
        have q57 := @inferInstance _ q25
        have q68 := @Finite.instProd Bool
        have q71 := NSA.instAllLegalEl (NSA.fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)))
        have q78 := NSA.instAllLegalEl (NSA.fixed (Option ((_ : PUnit.{1}) × ℕ)))
        have q135 := fun (q13 : Probe) (q14 : NSA.Obj.El q13.obj → NSA.Obj.El Block) (q15 : Plot q14) => have q16 := (@legal_auto _ _ _ (@Ray.instAllLegal G κ C (room T pos)) Z q13 :); have q17 := (Plot.app (@Ray.legal_pair G κ C
          (room T pos) q13) q16 :); have q69 : (∀ (q18 : NSA.Obj.El q13.obj), Transfer.Prog.Fits { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.fst.fst.snd × Bool × Fin ρ.fst.snd) } (fun
                                      (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.fst.fst.snd × Bool × Fin ρ.fst.snd) }) => Finset (Fin ρ.val.fst.fst.snd × Bool × Fin ρ.val.fst.snd)) (fun
                                      (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.fst.fst.snd × Bool × Fin ρ.fst.snd) }) => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ
                                      (Set.subset_univ {w : Fin ρ.val.fst.fst.snd × Bool × Fin ρ.val.fst.snd | w.1.val < ρ.val.snd}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun
                                      (ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) => Finite (Fin ρ.fst.fst.snd × Bool × Fin ρ.fst.snd)) (HFinite Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun
                                      (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (NSA.fixed ℕ) q47 (hval (q14 q18) + OfNat.ofNat (nat_lit 1))) q57) (HFinset Dot)) := (fun (q18 : NSA.Obj.El q13.obj) => let q43 := (hval (q14 q18) + 1 :);
          have q67 := (fun (q19 : ShelfModel.Stage) => have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q19) (@Transfer.tr_std q19 Type Bool) :); have q65 := (fun
          (q20 : ShelfModel.Sample → ℕ) (q21 : Rep q19 (QN 509700000) q20) => have q27 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ repeats _ q20 (@Transfer.Prog.models_empty q19) q21 :);
          have q28 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Block _ (fun i => Fin (q20 i)) (@Transfer.Prog.models_empty q19) q28 :); have q63 := (fun
          (q22 : ShelfModel.Sample → ℕ) (q23 : Rep q19 (QN 506000000) q22) => have q31 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ N _ q22 (@Transfer.Prog.models_empty q19) q23 :); have q32 := (Transfer.Prog.rep_readType _
          (fun ρ => Fin ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bank _ (fun i => Fin (q22 i)) q30 q32 :); have q34 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q33 :);
          have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Pairing _ (fun i => Bool × Fin (q22 i)) q29 q34 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q35 :);
          have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Dot _ (fun i => Fin (q20 i) × Bool × Fin (q22 i)) (@Transfer.Prog.models_empty q19) q36 :); have q38 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q37 :);
          have q61 := (fun (q39 : Reidx q19) (q40 : ∀ (i : ShelfModel.Sample), Finite (Fin (q20 (q39.run i)) × Bool × Fin (q22 (q39.run i)))) => have q44 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (QN 509700000) _
          (fun i => q20 (q39.run i)) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q21 q39) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (QN 506000000) _ (fun i => q22 (q39.run i)) q44
          (Rep.reidx q23 q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Block _ (fun i => Fin (q20 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q21 q39))) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bit _ (fun i => Bool)
          (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Bool) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bank _ (fun i => Fin (q22 (q39.run i))) q50 (@Transfer.Prog.rep_readType _ _ _ _ _
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q39.stage) (Rep.reidx q23 q39))) :); have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :);
          have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Pairing _ (fun i => Bool × Fin (q22 (q39.run i))) q49 q52 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :);
          have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Dot _ (fun i => Fin (q20 (q39.run i)) × Bool × Fin (q22 (q39.run i))) (@Transfer.Prog.models_empty q39.stage) q54 :); have q56 := (Transfer.Prog.rep_readType _
          (fun ρ => Finset ρ.2) _ _ q55 :); have q59 := (fun (q41 : ShelfModel.Sample → ℕ) (q42 : Rep q39.stage q43 q41) => have q46 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ q43 _ q41 q45 q42 :);
          have q48 := (@Transfer.Prog.models_assumeProof q39.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
          (NSA.fixed ℕ) q47 q43) (@inferInstance _ q25) (fun i => ⟨⟨⟨PUnit.unit, q20 (q39.run i)⟩, q22 (q39.run i)⟩, q41 i⟩) q40 q46 :); have q58 := (@Transfer.Prog.fits q39.stage
          ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun ρ => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ
          (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (HFinite Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => ℕ) (NSA.fixed ℕ) q47 q43) q57) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q20 (q39.run i)⟩, q22 (q39.run i)⟩, q41 i⟩, q40 i⟩) q48 q56 :); (Transfer.doneBase q39.stage _ q58 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q39.stage Type ℕ) q59 :) :); (Transfer.dischargeProof _ _ _ (@inferInstance _ q25) _ (Transfer.tr_fact (IsHFinite Dot) _ q38) q61 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q63 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q19 Type ℕ) q65 :) :); (Transfer.doneClose _ _ q67 :) :); have q74 := (fun (q72 : NSA.Obj.El q13.obj) => @instAddHy._proof_1 ℕ instAddNat (hval (q14 q72)) 1 :);
          have q75 := (@legal_auto _ _ _ (NSA.instAllLegalEl (NSA.fixed (Option Unit))) Transfer.Prog.empty q13 :); have q77 := (fun (q76 : NSA.Obj.El q13.obj) => @hval._proof_1 repeats (q14 q76) :); have q79 := (@legal_auto _ _ _ q78
          (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (NSA.fixed ℕ) Transfer.Prog.empty repeats) q13 :); have q80 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q79 q15 :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
          (fun i => hval (q14 i)) q75 (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q80) :); have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (NSA.fixed ℕ)) 1 q13 :); have q83 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q74
          (Transfer.Prog.plot_push _ (fun ρ => ℕ) q81 q82) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => ℕ) (@legal_auto _ _ _ q71 q47 q13) q83 :); have q85 := (@Transfer.Prog.plot_assumeProof _ _ (fun ρ => Finite
          (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ _ (fun (q70 : NSA.Obj.El q13.obj) => q57) q84 :); have q86 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pool _ _ _ _ _ qi2 qi3 qi4 pos z q13) (fun i => queue (hval (q14 i) + 1))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q85) :); have q87 := (Plot.app (@Scale.legal_sub G q13) (Plot.app q17 q86) :); have q132 := (fun (q88 : NSA.Obj.El q13.obj) => have q131 := (fun (q89 : ShelfModel.Stage) =>
          have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q89) (@Transfer.tr_std q89 Type Bool) :); have q129 := (fun (q90 : ShelfModel.Sample → ℕ) (q91 : Rep q89
          (QN 509700000) q90) => have q94 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ repeats _ q90 (@Transfer.Prog.models_empty q89) q91 :); have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q94 :);
          have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Block _ (fun i => Fin (q90 i)) (@Transfer.Prog.models_empty q89) q95 :); have q127 := (fun (q92 : ShelfModel.Sample → ℕ) (q93 : Rep q89 (QN 506000000) q92) =>
          have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ N _ q92 (@Transfer.Prog.models_empty q89) q93 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q98 :);
          have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bank _ (fun i => Fin (q92 i)) q97 q99 :); have q101 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q100 :); have q102 := (Transfer.Prog.models_push _
          (fun ρ => Type) q26 _ Pairing _ (fun i => Bool × Fin (q92 i)) q96 q101 :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Dot _
          (fun i => Fin (q90 i) × Bool × Fin (q92 i)) (@Transfer.Prog.models_empty q89) q103 :); have q105 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q104 :); have q125 := (fun (q106 : Reidx q89)
          (q107 : ∀ (i : ShelfModel.Sample), Finite (Fin (q90 (q106.run i)) × Bool × Fin (q92 (q106.run i)))) => have q110 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (QN 509700000) _ (fun i => q90 (q106.run i))
          (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q91 q106) :); have q111 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (QN 506000000) _ (fun i => q92 (q106.run i)) q110 (Rep.reidx q93 q106) :);
          have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Block _ (fun i => Fin (q90 (q106.run i))) (@Transfer.Prog.models_empty q106.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q91 q106))) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q106.stage)
          (@Transfer.tr_std q106.stage Type Bool) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Bank _ (fun i => Fin (q92 (q106.run i))) q115 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
          (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q106.stage) (Rep.reidx q93 q106))) :); have q117 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
          Type) q26 _ Pairing _ (fun i => Bool × Fin (q92 (q106.run i))) q114 q117 :); have q119 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q26 _ Dot _
          (fun i => Fin (q90 (q106.run i)) × Bool × Fin (q92 (q106.run i))) (@Transfer.Prog.models_empty q106.stage) q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q120 :); have q123 := (fun
          (q108 : ShelfModel.Sample → ℕ) (q109 : Rep q106.stage (hval (q14 q88)) q108) => have q112 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (NSA.fixed ℕ) _ (hval (q14 q88)) _ q108 q111 q109 :);
          have q113 := (@Transfer.Prog.models_assumeProof q106.stage ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => ℕ)
          (NSA.fixed ℕ) q47 (hval (q14 q88))) q57 (fun i => ⟨⟨⟨PUnit.unit, q90 (q106.run i)⟩, q92 (q106.run i)⟩, q108 i⟩) q107 q112 :); have q122 := (@Transfer.Prog.fits q106.stage
          ({ ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ // Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2) }) (fun ρ => Finset (Fin ρ.1.1.1.2 × Bool × Fin ρ.1.1.2)) (fun ρ => Set.Finite.toFinset (Set.Finite.subset Set.finite_univ
          (Set.subset_univ {w | w.1.val < ρ.1.2}))) (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) × ℕ) (fun ρ => Finite (Fin ρ.1.1.2 × Bool × Fin ρ.1.2)) (HFinite Dot) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × ℕ)
          (fun ρ => ℕ) (NSA.fixed ℕ) q47 (hval (q14 q88))) q57) (HFinset Dot) (fun i => ⟨⟨⟨⟨PUnit.unit, q90 (q106.run i)⟩, q92 (q106.run i)⟩, q108 i⟩, q107 i⟩) q113 q121 :); (Transfer.doneBase q106.stage _ q122 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q106.stage Type ℕ) q123 :) :); (Transfer.dischargeProof _ _ _ q57 _ (Transfer.tr_fact (IsHFinite Dot) _ q105) q125 :) :); (Transfer.dischargeFixed _ _ _ _ _
          (@Transfer.tr_std q89 Type ℕ) q127 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q89 Type ℕ) q129 :) :); (Transfer.doneClose _ _ q131 :) :); have q133 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q132
          (@Transfer.Prog.plot_assumeProof q13 _ _ _ _ (fun (q70 : NSA.Obj.El q13.obj) => q57) (@Transfer.Prog.plot_push q13 _ _ _ _ _ (@legal_auto _ _ _ q71 q47 q13) (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q80))) :);
          have q134 := (@Plot.app _ _ _ _ _ _ _ _ (@legal_pool _ _ _ _ _ qi2 qi3 qi4 pos z q13) (fun i => queue (hval (q14 i))) q133 :); (Plot.app q87 (Plot.app q17 q134) :)
        have q136 := @legal_fun (NSA.Obj.El Block) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn Block) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Ray.pair Z
          (z.pool (queue (hval i + 1))) - Ray.pair Z (z.pool (queue (hval i)))) q135
        have q137 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El Block) Scale.sum (instSummatorRElReval (HMeasure.count (HFinset.univ Block))) (fun i => Ray.pair Z (z.pool (queue (hval i + 1))) - Ray.pair Z (z.pool (queue
          (hval i)))) q136
        have q138 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q10 q11 _ (@instSupportCount Block (HFinset.univ Block))
        have q139 := @Scale.instIsStrictOrderedRingR G
        have q140 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard._proof_1 _ _ q8 q11
        have q141 := @instDisplayRElRevalCountUnivModerateResHnatCastRealHcard _ _ q8 (@Scale.Small.testable _ _ q7) q11
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay Scale.sum false (rich G)) _ _ _ _ q12 q137 sm q0)); exact z.silent_step Z fixed m
  rw [queue_zero,z.none,Ray.pair_zero,sub_zero,hcard_hFin] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.pair Z (X z full)
   have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509700000) 509999900 rfl
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := Q 509700000
   let q7 := Q 509999900
   let q8 := Tropic.Step.one q5
   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q7 q8) (@Iff.refl _) (Q_gap q3)
   let q10 := Scale.v locTier
   have q11 := Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
   have q12 := @Nat.le_of_ble_eq_true (Nat.succ 509999900) 510000000 rfl
   have q13 := @Iff.mp _ (¬Tropic.Cmp q5 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q12)
   let q14 := Tropic.Step.cost q5 (Scale.v locPrice)
   let q15 := Q 509300000
   let q16 := Scale.R.val (Scale.res G q15)
   let q17 := Tropic.Step.cost q5 q16
   let q18 := Q 506000000
   let q19 := Scale.R.val (Scale.res G q18)
   let q20 := Tropic.Step.cost q5 q19
   let q21 := q18 - q19
   let q22 := @max (NSA.Obj.El (NSA.fixed ℝ)) _ (Scale.R.val (q2 - 0)) (@Scale.R.val G 0)
   let q23 := z.pool (queue repeats)
   let q24 := Scale.R.val (Ray.pair Z q23)
   let q25 := q24 ^ 2
   let q26 := Scale.R.val (Ray.energy Z)
   let q27 := Scale.R.val (Ray.energy q23)
   let q28 := q26 * q27
   let q29 : (Hy ℝ) := hnatCast (HFinset.card (queue repeats))
   let q30 := q29 + 1
   let q31 := Tropic.Op.pow q5 q30 2
   let q32 := Tropic.Op.pow q5 q30 1
   let q33 := q30 ^ 3
   let q34 : (Hy ℝ) := hnatCast repeats
   have q35 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q36 : (Hy ℝ) := hnatCast N
   let q37 := 2 * q36
   let q38 := q34 * q37
   let q39 := Tropic.Op.mul q5 q29 q29
   let q40 := Scale.R.val q2
   let q41 := Tropic.Op.mul q5 q40 q34
   let q42 := Q 100
   let q43 := q15 - q16
   let q44 := Tropic.Step.cost q5 q10
   let q45 := Scale.R.val (Scale.res G q10)
   let q46 := Scale.res G q34 * q2
   let q47 := @max (NSA.Obj.El (NSA.fixed ℝ)) _ (Scale.R.val (q46 - Ray.pair Z q23)) (@Scale.R.val G 0)
   let q48 := Scale.R.val q46 - q24
   let q49 := q10 - q45
   let q50 := Scale.R.val (Scale.res G q34)
   let q51 := q34 - q50
   let q52 := Tropic.Op.mul q5 q40 q51
   have q53 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 11 (Q 510000000) 237 rfl rfl
   have q54 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 1 q8 237 rfl rfl
   let q55 := Tropic.Step.two q5
   let q56 := Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q55 q42) q18) q15) q6) q7) (Scale.v G)
   have q57 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q56)
   have q58 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) q57
   have q59 := @Iff.mp _ (¬Tropic.Cmp q5 q55 (Q 510000000) q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q60 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                       (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                       (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                       (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                       q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 237 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 11))))) 237 rfl rfl
   have q61 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ q58 q60
   have q62 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q56 _ q6 (@Tropic.Mag.leftMark q5 q56 _ q7 (@Tropic.Mag.leftMark q5 q56 _ _ (Tropic.Mag.rootMark q5 q56))))
   have q63 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 9 (Tropic.Step.cost q5 q18) 237 rfl rfl
   have q64 := Tropic.Mag.marked _ _ _ _ _ q63 (Tropic.Mag.rightMark _ _ _ _ q62)
   have q65 := @Nat.le_of_ble_eq_true (Nat.succ 100) 506000000 rfl
   have q66 := @Iff.mp _ (¬Tropic.Cmp q5 q42 q18 q8) (@Iff.refl _) (Q_gap q65)
   have q67 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 q56 _ q18 q62)
   have q68 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 10 q18 237 rfl rfl) _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) q67
   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ (Tropic.Mag.plus _ _ _ _ q64 _ q68)
   have q70 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 10 q18 237 rfl rfl
   have q71 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                       (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                       (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                       (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                       q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 237 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 10))))))) 237 rfl rfl
   have q72 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q66 q11 _ q69 q71
   have q73 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q56 _ q6 (@Tropic.Mag.leftMark q5 q56 _ q7 (@Tropic.Mag.leftMark q5 q56 _ _ (Tropic.Mag.rootMark q5 q56))))
   have q74 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 5 (Tropic.Step.cost q5 q15) 237 rfl rfl
   have q75 := @Nat.le_of_ble_eq_true (Nat.succ 506000000) 509300000 rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q5 q18 q15 q8) (@Iff.refl _) (Q_gap q75)
   have q77 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 6 q15 237 rfl rfl) _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) q67
   have q78 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q73) _ q77
   have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q78
   have q80 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 6 q15 237 rfl rfl
   have q81 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                       (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                       (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                       (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                       q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 237 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 6))))))) 237 rfl rfl
   have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q76 q11 _ q79 q81
   have q83 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q61 q72) q82
   have q84 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 13 (Tropic.Step.cost q5 q6) 237 rfl rfl
   have q85 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q56 _ q7 (@Tropic.Mag.leftMark q5 q56 _ _ (Tropic.Mag.rootMark q5 q56)))
   have q86 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509700000 rfl
   have q87 := @Iff.mp _ (¬Tropic.Cmp q5 q15 q6 q8) (@Iff.refl _) (Q_gap q86)
   have q88 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 12 q6 237 rfl rfl) _ _ q84 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q87) q67
   have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q84 q85) _ q88
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q89
   have q91 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 12 q6 237 rfl rfl
   have q92 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                       (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                       (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                       (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                       q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 237 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 13))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 12))))))) 237 rfl rfl
   have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q90 q92
   have q94 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                          (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                          q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                          Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18
                                          (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23
     (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h =>
     q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43))
     (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h =>
     q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 15 (Tropic.Step.cost q5 q7) 237 rfl rfl
   have q95 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 q56 _ _ (Tropic.Mag.rootMark q5 q56))
   have q96 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) q67
   have q97 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q94 q95) _ q96
   have q98 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q97
   have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q98 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q100 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q93) q99
   have q101 := Tropic.Mag.joinOut _ _ _ _ q100 (@Tropic.Mag.forceOut q5 _ q56 q7 q8 _ q54 _ _ q53 q13 q11 _ q58 q60)
   have q103 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q55 q18) q15) q6) q7) (Scale.v G))
   have q104 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q103)
   have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ q104 q60
   have q106 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q103)))
   have q107 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q103)))
   have q108 := Tropic.Mag.weak _ _ _ q55 _ _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.leftMark _ _ _ _ q107)
   have q109 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q106) _ q108
   have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q109
   have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q76 q11 _ q110 q81
   have q112 := Tropic.Mag.marked _ _ _ _ _ q84 (@Tropic.Mag.rightMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q103)))
   have q113 := Tropic.Mag.plus _ _ _ _ q112 _ (@Tropic.Mag.weak q5 _ _ q55 q6 _ q91 _ _ q84 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.leftMark _ _ _ _ q107))
   have q114 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q113
   have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q114 q92
   have q116 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q111) q115
   have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q7 _ q94 (@Tropic.Mag.rightMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q103))) _ (@Tropic.Mag.weak q5 _ _ q55 q7 _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q94
     (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.leftMark _ _ _ _ q107))
   have q118 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q117
   have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q118 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q120 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q119) (@Tropic.Mag.forceOut q5 _ _ q7 q8 _ q54 _ _ q53 q13 q11 _ q104 q60)
   have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ q18 _ q63 (@Tropic.Mag.rightMark q5 _ q55 q18 q107)) _
     (@Tropic.Mag.weak q5 _ _ q55 q18 _ q70 _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.leftMark _ _ _ _ q107)))
   have q124 := fun (q102 : ¬Tropic.Cmp q5 (Scale.v G) q18 q8) => have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q102 q11 _ q121 q71 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q122) :)
   have q125 := Tropic.Op.impApp _ _ (@Scale.res_approx G q18) (Classical.byContradiction q124)
   have q126 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q21) (@Iff.refl _) q125
   let q130 := Tropic.Step.zero q5
   have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ (@Tropic.Mag.weak q5 _ _ _ _ _ q53 q8 _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.rightMark q5 _ q55 _ (@Tropic.Mag.rootMark q5 _))) q60
   let q134 := Tropic.Mag.join q5 q55 (Scale.v G)
   have q135 := Tropic.Mag.strong _ _ q134 _ _ _ q54 _ _ q70 q66 q11
   have q136 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q5 q134)
   have q140 := fun (q131 : Tropic.Promo q5 true q18 q21) => have q133 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q131) (Tropic.Step.cmp_z _ _ _ _ q66) :); have q137 := (Tropic.Mag.weak _ _ _ q55 _ _ q70 _ _
     (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q131) (Tropic.Step.cmp_z _ _ _ _ q66) q136 :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) _ _ q54 q126 q133 _
     (Tropic.Mag.plus _ _ _ _ q135 _ q137) (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q138) :)
   let q141 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q142 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q141)
   have q143 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q144 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q145 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q143 q144
   have q146 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q18 q19) (Tropic.X.NF.atom q5 q18) (Tropic.X.NF.atom q5 q19) q145
   have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q148 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5))
   have q149 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q147 q143 q148
   have q150 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q18 true q21 q142 q146 q140) q149
   have q151 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q153 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q154 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q143 q153
   have q155 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q158 := fun (q129 : ¬Tropic.Promo q5 true q18 q19) => have q152 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q5 q18 _ q19 _ (Tropic.X.NF.atom q5 q19) q129) q151 :); have q156 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q152 q150 q154) (Tropic.X.NF.atom q5 q18) q155 :); (@Iff.mp (0 < q18) (¬Tropic.Good q5 true true q18) (Tropic.Op.ltNot q5 q130 q18) (@And.left _ _ (@Q_large _)) q156 :)
   let q159 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q160 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q159)
   have q161 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q155 q160
   have q162 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q36 q18) (Tropic.X.NF.atom q5 q36) (Tropic.X.NF.atom q5 q18) q161
   have q163 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q36 q18) (@QN_cast _))
   have q165 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158)
   have q166 := Tropic.Step.cmp_link _ q55 _ _ q165 (Tropic.Step.cmp_z _ _ _ _ q66)
   have q168 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q134 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ (@Tropic.Mag.scaleLB q5 _ q134 q19 _ (@Tropic.spot_intro q5 _ 7 q20 237 rfl rfl))
   have q172 := fun (q170 : Tropic.Good q5 false false q20) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q170)
   have q176 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 7 q20 237 rfl rfl
   have q179 := @Iff.mp _ (¬Tropic.Cmp q5 q55 q18 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q180 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                        (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                        (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                        (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                        q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 237 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 8)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 237 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 10))))))) 237 rfl rfl
   have q182 := fun (q169 : Tropic.Cmp q5 q55 q20 q8) => have q173 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q20 237 rfl rfl) _ _ q54 q169 q172 (Tropic.Mag.rootMark q5 q55) :); have q174 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q55 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q173 :); have q175 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 7 q20 237 rfl rfl) _ q174
     (@Tropic.checked q5 _ _ 237 rfl rfl) :); have q177 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q55 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ (Tropic.Mag.marked _ _ _ _ _ q176 q175) :); have q178 := (Tropic.Mag.plus _ _ _ _ q177 _
     (@Tropic.Mag.plus q5 _ q55 _ (@Tropic.Mag.weak q5 _ q55 q55 q19 _ (@Tropic.spot_intro q5 _ 8 q19 237 rfl rfl) q20 _ q176 (@Tropic.Step.cost_lb q5 q19) q166 (Tropic.Mag.rootMark q5 q55)) _ (@Tropic.Mag.weak q5 _ q55 q55 q18 _ q70 q19 _
     (@Tropic.spot_intro q5 _ 8 q19 237 rfl rfl) q165 (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.rootMark q5 q55))) :); have q181 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q179 q11 _ q178 q180 :); (Tropic.Mag.finish _ _ q181 :)
   have q183 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 8 q19 237 rfl rfl
   have q184 := Tropic.Mag.weak _ _ _ q55 _ _ q176 _ _ q183 (Tropic.Step.cost_ub _ _ q182) q172 q136
   have q188 := fun (q164 : Tropic.Promo q5 false q19 q21) => have q167 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q164) q166 :); have q185 := (Tropic.Mag.plus _ _ _ _ q184 _
     (@Tropic.Mag.weak q5 _ q134 q55 q19 _ q183 q21 _ (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q164) q166 q136) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) _ _ q54 q126 q167 _ (Tropic.Mag.plus _ _ _ _ q168 _ q185) (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q186) :)
   have q189 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q141)
   have q190 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q155 q189
   have q191 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q141) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q159)
   have q192 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q190 q191
   have q193 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q19 _ _ _ q162 q163) (Tropic.X.D.lack _ _ _ _ _ q146 q188) q192
   have q194 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q196 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q197 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q141)
   have q198 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q196 q197
   have q202 := fun (q128 : ¬Tropic.Cmp q5 q55 q19 q36) => have q195 := (Tropic.X.D.small q5 true q19 true q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q159) (Tropic.X.NF.atom q5 q36) q128 :);
     have q199 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q195 q194) q193 q198 :); have q200 := (Tropic.X.D.doneNeg _ _ _ _ _ q199 (Tropic.X.NF.atom q5 q19) q143 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q158) q200 :)
   have q203 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q202) q166
   have q206 := fun (q204 : ¬Tropic.Good q5 true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q130 q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q204)
   let q207 := Tropic.Op.mul q5 q36 q6
   have q208 := Tropic.Step.prod_sign q5 q36 q6 q207 (@Eq.refl (Hy ℝ) q207) false false (trop_hnatCast (QN 506000000)) (Classical.byContradiction q206)
   have q210 := Tropic.Mag.marked _ _ _ _ _ q63 (@Tropic.Mag.rightMark q5 _ q42 q18 (@Tropic.Mag.leftMark q5 _ _ q15 (@Tropic.Mag.rootMark q5 _)))
   have q211 := Tropic.Mag.plus _ _ _ _ q210 _ (@Tropic.Mag.weak q5 _ _ q55 q18 _ q70 _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.twoMark q5 _))
   have q212 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q211
   have q213 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q66 q11 _ q212 q71
   let q214 := Tropic.Mag.join q5 (Tropic.Mag.join q5 q42 q18) q15
   have q215 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q5 q214)
   have q216 := Tropic.Mag.weak _ _ _ q55 _ _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q5 q214)
   have q217 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q215) _ q216
   have q218 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q217
   have q219 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q76 q11 _ q218 q81
   have q226 := fun (q224 : Tropic.Good q5 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q224)
   have q230 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 3 q17 237 rfl rfl
   have q235 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q55 q15) q6) q7) (Scale.v G))
   have q236 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q235)
   have q237 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ q236 q60
   have q238 := Tropic.Mag.marked _ _ _ _ _ q84 (@Tropic.Mag.rightMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q235)))
   have q239 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q235)))
   have q240 := Tropic.Mag.weak _ _ _ q55 _ _ q91 _ _ q84 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q87) q239
   have q241 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ (Tropic.Mag.plus _ _ _ _ q238 _ q240)
   have q242 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q241 q92
   have q243 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q7 _ q94 (@Tropic.Mag.rightMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q235))) _ (@Tropic.Mag.weak q5 _ _ q55 q7 _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q94
     (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) q239)
   have q244 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q243
   have q245 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q244 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q246 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q242) q245
   have q247 := Tropic.Mag.joinOut _ _ _ _ q246 (@Tropic.Mag.forceOut q5 _ _ q7 q8 _ q54 _ _ q53 q13 q11 _ q236 q60)
   have q248 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q235)))
   have q249 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q248) _ (@Tropic.Mag.weak q5 _ _ q55 q15 _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) q239)
   have q250 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q249
   have q253 := fun (q234 : ¬Tropic.Cmp q5 (Scale.v G) q15 q8) => have q251 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q234 q11 _ q250 q81 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q247 q251) :)
   have q254 := Tropic.Op.impApp _ _ (@Scale.res_approx G q15) (Classical.byContradiction q253)
   have q255 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q43) (@Iff.refl _) q254
   have q259 := fun (q233 : Tropic.Promo q5 true q15 q43) => have q256 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q233) (Tropic.Step.cmp_z _ _ _ _ q76) :); have q257 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 _ 37 q43 237 rfl rfl) _ _ q54 q255 q256 _ (@Tropic.Mag.plus q5 _ q134 _ (@Tropic.Mag.strong q5 _ q134 q18 q8 _ q54 q15 _ q80 q76 q11) _ (@Tropic.Mag.weak q5 _ q134 q55 q15 _ q80 q43 _
     (@Tropic.spot_intro q5 _ 37 q43 237 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q233) (Tropic.Step.cmp_z _ _ _ _ q76) q136)) (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q257) :)
   let q260 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q261 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q262 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q263 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q261 q262
   have q264 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q15 q16) (Tropic.X.NF.atom q5 q15) (Tropic.X.NF.atom q5 q16) q263
   have q265 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q266 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q265 q261 q148
   have q267 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q5 q15 true q43 q260 q264 q259) q266
   have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q270 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q271 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q261 q270
   have q273 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q276 := fun (q232 : ¬Tropic.Promo q5 true q15 q16) => have q268 := (Tropic.X.D.lack q5 q15 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q16) q232 :); have q272 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q268 q269) q267 q271 :); have q274 := (Tropic.X.D.doneNeg _ _ _ _ _ q272
     (Tropic.X.NF.atom q5 q15) q273 :); (@Iff.mp (0 < q15) (¬Tropic.Good q5 true true q15) (Tropic.Op.ltNot q5 q130 q15) (@And.left _ _ (@Q_large _)) q274 :)
   have q277 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q276)
   have q278 := Tropic.Step.cmp_link _ q55 _ _ q277 (Tropic.Step.cmp_z _ _ _ _ q76)
   have q279 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 4 q16 237 rfl rfl) _ _ q230 (Tropic.Step.cost_lb q5 q16) q278 (Tropic.Mag.rootMark q5 q55)
   have q280 := Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.weak q5 _ q55 q55 q15 _ q80 q16 _ (@Tropic.spot_intro q5 _ 4 q16 237 rfl rfl) q277 (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.rootMark q5 q55))
   have q281 := @Iff.mp _ (¬Tropic.Cmp q5 q55 q15 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q282 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                        (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                        (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                        (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                        q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 237 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 4)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 237 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 6))))))) 237 rfl rfl
   have q284 := fun (q223 : Tropic.Cmp q5 q55 q17 q8) => have q227 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q17 237 rfl rfl) _ _ q54 q223 q226 (Tropic.Mag.rootMark q5 q55) :); have q228 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q55 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q227 :); have q229 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q17 237 rfl rfl) _ q228
     (@Tropic.checked q5 _ _ 237 rfl rfl) :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q55 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ (Tropic.Mag.marked _ _ _ _ _ q230 q229) :);
     have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q281 q11 _ (Tropic.Mag.plus _ _ _ _ q231 _ q280) q282 :); (Tropic.Mag.finish _ _ q283 :)
   have q285 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 4 q16 237 rfl rfl
   have q286 := Tropic.Mag.weak _ _ _ q55 _ _ q230 _ _ q285 (Tropic.Step.cost_ub _ _ q284) q226 (Tropic.Mag.twoMark q5 q214)
   have q287 := Tropic.Mag.plus _ _ _ _ q286 _ (Tropic.Mag.marked _ _ _ _ _ q74 q215)
   have q291 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q134 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ (@Tropic.Mag.scaleLB q5 _ q134 q16 _ q230)
   have q295 := fun (q289 : Tropic.Promo q5 false q16 q43) => have q290 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q289) q278 :); have q292 := (Tropic.Mag.plus _ _ _ _ q291 _ (@Tropic.Mag.plus q5 _ q134 _
     (@Tropic.Mag.weak q5 _ q134 q55 q17 _ q230 q16 _ q285 (Tropic.Step.cost_ub _ _ q284) q226 q136) _ (@Tropic.Mag.weak q5 _ q134 q55 q16 _ q285 q43 _ (@Tropic.spot_intro q5 _ 37 q43 237 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q289) q278 q136)) :); have q293 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 37 q43 237 rfl rfl) _ _ q54 q255 q290 _ q292 (@Tropic.checked q5 _ _ 237 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q293) :)
   have q297 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q298 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q273 q297
   have q302 := fun (q288 : ¬Tropic.Cmp q5 q55 q16 q15) => have q296 := (Tropic.X.D.small q5 true q16 true q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q15 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q15) q288 :); have q299 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q296 q265) (Tropic.X.D.lack _ _ _ _ _ q264 q295) q298 :);
     have q300 := (Tropic.X.D.doneNeg _ _ _ _ _ q299 (Tropic.X.NF.atom q5 q16) q261 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q276) q300 :)
   have q303 := Tropic.Mag.weak _ _ _ _ _ _ q285 _ _ q80 (Classical.byContradiction q302) q278 (Tropic.Mag.twoMark q5 q214)
   have q304 := Tropic.Mag.plus _ _ _ _ q287 _ (Tropic.Mag.plus _ _ _ _ q216 _ q303)
   have q305 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 3 q17 237 rfl rfl) _ q304 (@Tropic.checked q5 _ _ 237 rfl rfl)
   let q310 := Tropic.Op.sub q5 q22 q130
   have q311 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q312 := Tropic.X.NF.sub _ _ _ _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) _ (Tropic.Op.subRow q5 q22 q130) (Tropic.X.NF.atom q5 q22) (@Eq.refl (Hy ℝ) q130) q311
   have q319 := Tropic.Op.subRow q5 q22 (@HSub.hSub (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) _ q40 (@Scale.R.val G 0))
   let q320 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q321 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q320
   have q322 := Tropic.X.NF.sub q5 q40 q130 (@HSub.hSub (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) _ q40 (@Scale.R.val G 0)) q320 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q5)) q320
     (Tropic.Op.subRow q5 q40 q130) (Tropic.X.NF.atom q5 q40) (@Eq.refl (Hy ℝ) q130) q321
   have q323 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q324 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q325 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q323 q324
   have q326 := Tropic.X.NF.sub _ _ _ _ _ _ _ q319 (Tropic.X.NF.atom q5 q22) q322 q325
   have q327 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q328 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q323 q327 q148
   have q331 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q332 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q333 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q323 q332
   have q335 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q345 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q6 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q345 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q347 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q348 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q347
   have q349 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q348
   have q350 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q346 q349
   have q351 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q34 q6) (Tropic.X.NF.atom q5 q34) (Tropic.X.NF.atom q5 q6) q350
   have q352 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q34 q6) (@QN_cast _))
   have q354 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q347 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q355 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q347 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q356 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q345)
   have q357 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q355 q356
   have q361 := fun (q344 : ¬Tropic.Cmp q5 q55 q6 q34) => have q353 := (Tropic.X.D.small q5 true q6 true q34 q348 (Tropic.X.NF.atom q5 q34) q344 :); have q358 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q353 q354)
     (Tropic.X.D.good _ _ q6 _ _ _ q351 q352) q357 :); have q359 := (Tropic.X.D.doneNeg _ _ _ _ _ q358 (Tropic.X.NF.atom q5 q6) q346 :);
     (@Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 q130 q6) (@And.left _ _ (@Q_large _)) q359 :)
   have q362 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87)
   let q367 := q50 * q40
   let q368 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q369 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q368
   let q370 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q369
   have q371 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q368
   have q372 := @Cash.Proof.preR _ (Tropic.X.NF.setup q5) q40 _ _ _ 1 q371
   have q373 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q372 rfl
   have q374 := Tropic.X.NF.mul q5 q50 q40 q367 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q368) q320 q370 (@Eq.refl (Hy ℝ) q367) (Tropic.X.NF.atom q5 q50) (Tropic.X.NF.atom q5 q40) q373
   let q375 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q376 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q375
   let q377 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q370 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q375)
   have q378 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q375 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q379 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) q370
   have q380 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q378 q379
   have q381 := Tropic.X.NF.sub q5 q367 q24 q48 q370 q376 q377 (Tropic.Op.subRow q5 q367 q24) q374 (Tropic.X.NF.atom q5 q24) q380
   have q383 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ q214 q6 (@Tropic.Mag.leftMark q5 _ _ q45 (@Tropic.Mag.rootMark q5 _)))
   have q384 := Tropic.Mag.marked _ _ _ _ _ q63 (Tropic.Mag.rightMark _ _ _ _ q383)
   have q385 := Tropic.Mag.plus _ _ _ _ q384 _ (@Tropic.Mag.weak q5 _ _ q55 q18 _ q70 _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.twoMark q5 _))
   have q386 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q385
   have q387 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q66 q11 _ q386 q71
   have q388 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ q214 q6 (@Tropic.Mag.leftMark q5 _ _ q45 (@Tropic.Mag.rootMark q5 _)))
   have q389 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q74 q388) _ (@Tropic.Mag.weak q5 _ _ q55 q15 _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) (@Tropic.Mag.twoMark q5 _))
   have q390 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q389
   have q391 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q76 q11 _ q390 q81
   have q392 := Tropic.Mag.marked _ _ _ _ _ q84 (@Tropic.Mag.rightMark q5 _ q214 q6 (@Tropic.Mag.leftMark q5 _ _ q45 (@Tropic.Mag.rootMark q5 _)))
   have q393 := Tropic.Mag.plus _ _ _ _ q392 _ (@Tropic.Mag.weak q5 _ _ q55 q6 _ q91 _ _ q84 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q5 _))
   have q394 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q393
   have q395 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q394 q92
   have q396 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q387 q391) q395
   have q399 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q5 _ _ q15 (@Tropic.Mag.leftMark q5 _ q214 q6 (@Tropic.Mag.rootMark q5 _)))
   have q400 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q63 q399) _ (@Tropic.Mag.weak q5 _ _ q55 q18 _ q70 _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) (@Tropic.Mag.twoMark q5 _))
   have q401 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q400
   have q402 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q70 q66 q11 _ q401 q71
   have q403 := Tropic.Mag.marked _ _ _ _ _ q74 (@Tropic.Mag.rightMark q5 _ _ q15 (@Tropic.Mag.leftMark q5 _ q214 q6 (@Tropic.Mag.rootMark q5 _)))
   have q404 := Tropic.Mag.plus _ _ _ _ q403 _ (@Tropic.Mag.weak q5 _ _ q55 q15 _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) (@Tropic.Mag.twoMark q5 _))
   have q405 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q404
   have q406 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q80 q76 q11 _ q405 q81
   have q407 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q6 _ q84 (@Tropic.Mag.rightMark q5 _ q214 q6 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 _ _ q55 q6 _ q91 _ _ q84 (Tropic.Step.cost_lb q5 q6)
     (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q5 _))
   have q408 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q407
   have q409 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q408 q92
   have q410 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q402 q406) q409
   have q413 := fun (q411 : Tropic.Good q5 false false q44) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q411)
   have q414 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 38 q44 237 rfl rfl
   let q415 := Tropic.Mag.join q5 q214 q6
   have q422 := fun (q398 : Tropic.Cmp q5 q55 q44 q8) => have q416 := (Tropic.Mag.weak _ _ _ _ _ _ q414 _ _ q54 q398 q413 (Tropic.Mag.twoMark q5 q415) :); have q417 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _
     (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q416 :); have q418 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 38 q44 237 rfl rfl) _ q417 (@Tropic.checked q5 _ _ 237 rfl rfl) :);
     have q419 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q54 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q418 :); have q420 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _
     (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q419 (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q410 q420) :)
   have q425 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q55 q7) (Scale.v G))
   have q426 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q425)
   have q427 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ q426 q60
   have q428 := Tropic.Mag.joinOut _ _ _ _ q427 (@Tropic.Mag.forceOut q5 _ _ q7 q8 _ q54 _ _ q53 q13 q11 _ q426 q60)
   have q431 := fun (q424 : ¬Tropic.Cmp q5 (Scale.v G) q10 q8) => have q429 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl) q424 q11 _ (@Tropic.Mag.weak q5 _ _ q7 q10 _
     (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl) q8 _ q54 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q55 q44 q10 (Tropic.Step.cost_ub _ _ q422) q413) (@Tropic.Mag.rightMark q5 _ q55 q7 (@Tropic.Mag.leftMark q5 _ _ _ q425)))
     (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q428 q429) :)
   have q432 := Tropic.Op.impApp _ _ (@Scale.res_approx G q10) (Classical.byContradiction q431)
   have q433 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q49) (@Iff.refl _) q432
   have q434 := Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.cost_ub _ _ q422) q413
   have q435 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q134 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ (@Tropic.Mag.scaleLB q5 _ q134 q10 _ q414)
   have q439 := fun (q423 : Tropic.Cmp q5 q55 q10 q49) => have q436 := (Tropic.Mag.plus _ _ _ _ q435 _ (@Tropic.Mag.plus q5 _ q134 _ (@Tropic.Mag.weak q5 _ q134 q55 q44 _ q414 q10 _ (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl)
     (Tropic.Step.cost_ub _ _ q422) q413 q136) _ (@Tropic.Mag.weak q5 _ q134 q55 q10 _ (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl) q49 _ (@Tropic.spot_intro q5 _ 44 q49 237 rfl rfl) q423 q434 q136)) :);
     have q437 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 44 q49 237 rfl rfl) _ _ q54 q433 (Tropic.Step.cmp_link _ _ _ _ q423 q434) _ q436 (@Tropic.checked q5 _ _ 237 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q437) :)
   have q440 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q441 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q442 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q440 q441
   have q443 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q10 q45) (Tropic.X.NF.atom q5 q10) (Tropic.X.NF.atom q5 q45) q442
   have q444 := Tropic.X.D.small q5 false q10 false q49 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q45 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))) q443 q439
   have q446 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q45 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q447 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q446 q441
   have q450 := fun (q397 : ¬Tropic.Cmp q5 q55 q10 q45) => have q445 := (Tropic.X.D.small q5 false q10 false q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q45 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q45) q397 :); have q448 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q445 q444 q447) (Tropic.X.NF.atom q5 q10) :);
     (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.cost_ub _ _ q422) q413 q448 :)
   have q451 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q450) q434
   have q452 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 40 q45 237 rfl rfl
   have q453 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 39 (Tropic.Step.cost q5 q45) 237 rfl rfl
   let q454 := Tropic.Mag.join q5 q415 q45
   have q455 := Tropic.Mag.weak _ _ _ q55 _ _ q452 _ _ q453 (Tropic.Step.cost_lb q5 q45) q451 (Tropic.Mag.twoMark q5 q454)
   have q456 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q45 _ (@Tropic.spot_intro q5 _ 39 _ 237 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ q45 (@Tropic.Mag.rootMark q5 _))) _ q455
   have q457 := Tropic.Mag.plus _ _ _ _ q456 _ (@Tropic.Mag.plus q5 _ q454 _ (@Tropic.Mag.weak q5 _ q454 q55 q44 _ q414 q10 _ (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl) (Tropic.Step.cost_ub _ _ q422) q413 (Tropic.Mag.twoMark q5 q454)) _
     (@Tropic.Mag.weak q5 _ q454 q55 q10 _ (@Tropic.spot_intro q5 _ 41 q10 237 rfl rfl) q45 _ q452 (Classical.byContradiction q450) q434 (Tropic.Mag.twoMark q5 q454)))
   have q458 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 38 q44 237 rfl rfl) _ q457 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q459 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q54 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) q458
   have q460 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q459 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q463 := fun (q461 : Tropic.Cmp q5 q45 q8 q47) => Iff.mp (@Iff.refl _) h (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q461)
   have q465 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q375 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q466 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q369 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q467 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q468 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q466 q467
   have q469 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q470 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q468 q465 q469
   have q471 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q47 q48) (Tropic.X.NF.atom q5 q47) q381 q470
   have q472 := Tropic.X.D.good _ true q48 false _ _ q471 (Tropic.Op.maxX q5 q48 q130)
   have q474 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q475 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q476 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q369)
   have q477 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q475 q476
   have q478 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q369) q376
   have q479 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q477 q478
   have q481 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q466 q465 q148
   have q486 := Tropic.Mag.forceMark _ _ _ _ _ q230 _ (@Tropic.Mag.plus q5 _ q454 _ (@Tropic.Mag.plus q5 _ q454 _ (@Tropic.Mag.weak q5 _ q454 q55 q17 _ q230 q16 _ q285 (Tropic.Step.cost_ub _ _ q284) q226 (Tropic.Mag.twoMark q5 q454)) _
     (Tropic.Mag.marked _ _ _ _ _ q74 q388)) _ (@Tropic.Mag.plus q5 _ q454 _ (@Tropic.Mag.weak q5 _ q454 q55 q15 _ q80 _ _ q74 (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q5 q454)) _
     (@Tropic.Mag.weak q5 _ q454 q55 q16 _ q285 q15 _ q80 (Classical.byContradiction q302) q278 (Tropic.Mag.twoMark q5 q454)))) (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q489 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 33 q40 237 rfl rfl
   have q490 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 28 q34 237 rfl rfl
   have q491 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 34 q41 237 rfl rfl
   have q500 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q369 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q501 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q500 q378 q148
   have q503 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q368
   have q504 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q40 _ _ _ 1 q503
   have q505 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q504 rfl
   have q506 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q347
   have q507 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q40 _ _ _ 1 q506
   have q508 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q507 rfl
   let q509 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347)
   have q510 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q369) q509
   have q511 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q505 q508 q510
   have q512 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q368 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q513 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q512 q349
   have q514 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q34 q50) (Tropic.X.NF.atom q5 q34) (Tropic.X.NF.atom q5 q50) q513
   have q515 := Tropic.X.NF.mul _ q40 q51 q52 _ _ _ (@Eq.refl (Hy ℝ) q52) (Tropic.X.NF.atom q5 q40) q514 q511
   have q519 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q55 q6) q7) (Scale.v G))
   have q520 := Tropic.Mag.weak _ _ _ _ _ _ q53 _ _ q54 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q13) (Tropic.Mag.rightMark _ _ _ _ q519)
   have q521 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q53 q59 q11 _ q520 q60
   have q522 := Tropic.Mag.weak _ _ _ q55 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) _ _ q94 (Tropic.Step.cost_lb q5 q7) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q5 _ q55 q6 (@Tropic.Mag.leftMark q5 _ _ q7
     (@Tropic.Mag.leftMark q5 _ _ _ q519)))
   have q523 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 _ _ q7 _ q94 (@Tropic.Mag.rightMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q519))) _ q522
   have q524 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q523
   have q525 := Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 14 q7 237 rfl rfl) q9 q11 _ q524 (@Tropic.checked q5 _ _ 237 rfl rfl)
   have q526 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q521 q525) (@Tropic.Mag.forceOut q5 _ _ q7 q8 _ q54 _ _ q53 q13 q11 _ q520 q60)
   have q527 := Tropic.Mag.marked _ _ _ _ _ q84 (@Tropic.Mag.rightMark q5 _ q55 q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q519)))
   have q528 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q527
   have q529 := Tropic.Mag.weak _ _ _ q55 _ _ q91 _ _ q84 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.leftMark q5 _ q55 q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q519)))
   have q536 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q345 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q537 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q34 q6) (@QN_cast _))
   have q538 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q346 q354 q148
   have q539 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q34 _ _ _ q351 q537) q538
   have q540 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q347)
   have q541 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q346 q540
   have q557 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q558 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q466 q557 q148
   have q560 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347))
   have q561 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q466 q560
   have q562 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347)) q376
   have q563 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q561 q562
   have q565 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347))
   have q566 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q378 q565
   have q568 := Tropic.X.NF.mul _ q40 q34 q41 _ _ _ rfl (Tropic.X.NF.atom q5 q40) (Tropic.X.NF.atom q5 q34) q508
   have q569 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q40 (nat_lit 1) q347) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q576 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 18 q24 237 rfl rfl
   have q577 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 19 q25 237 rfl rfl
   have q583 := Tropic.Step.square q5 q24 q25 (Tropic.Op.powTwo q5 q24)
   let q584 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q585 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) q584)
   have q586 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q584
   have q587 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q26 _ _ _ 1 q586
   have q588 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q587 rfl
   have q589 := Tropic.X.NF.mul q5 q26 q27 q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q584) q585 (@Eq.refl (Hy ℝ) q28) (Tropic.X.NF.atom q5 q26) (Tropic.X.NF.atom q5 q27) q588
   have q591 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) q584) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q592 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q593 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q24 _ _ _ 1 1 q592
   have q594 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q593 rfl
   have q595 := Tropic.X.NF.mul q5 q24 q24 q25 q376 q376 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.Op.powTwo q5 q24) (Tropic.X.NF.atom q5 q24) (Tropic.X.NF.atom q5 q24) q594
   have q596 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q26 (nat_lit 1) q584) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q597 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q598 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q596 q597
   have q599 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q25 q28) q595 q589 q598
   have q600 := @Iff.mp (Scale.R.val (Ray.pair Z q23 ^ 2) ≤ Scale.R.val (Ray.energy Z * Ray.energy q23) :) (Tropic.Good q5 true true (Tropic.Op.sub q5 q25 q28)) (Tropic.Op.leSub q5 q25 q28) (@Iff.mp _ _ (@RTrop.le G _ _)
     (@Ray.cs G κ C _ Z q23))
   have q601 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q602 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q601 q596 q148
   have q603 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q25 _ _ _ q599 q600) q602
   have q604 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q605 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q596 q604
   have q607 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q24 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q612 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 20 q26 237 rfl rfl
   have q613 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 21 q27 237 rfl rfl
   have q614 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 22 q28 237 rfl rfl
   have q625 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q592 rfl
   let q626 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q627 := Tropic.X.NF.scale q5 q8 2 q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) 0 2 1 0 rfl (Tropic.Op.castRow q5 2) (Tropic.X.NF.one q5) q625
   have q630 := fun (q628 : ¬Tropic.Good q5 true false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q5 2) (Tropic.Step.sign_cover _ _ q628)
   have q631 := Tropic.X.D.good _ _ q8 _ _ _ q627 (Classical.byContradiction q630)
   have q632 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q592 rfl
   have q633 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q631 q632) (Tropic.X.NF.one q5)
   have q634 := Tropic.Op.aliasEq _ _ _ (Tropic.Op.powOne q5 q30)
   let q635 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   let q636 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q635
   let q637 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q626 q636
   have q638 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q636 q626
   have q639 := Tropic.X.NF.add _ q29 q8 q30 _ _ _ rfl (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.one q5) q638
   have q640 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q592 rfl
   have q641 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q635
   have q642 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q641 rfl
   have q643 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q626 q636
   have q644 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q640 q642 q643
   have q645 := Tropic.X.NF.scale q5 q30 q32 q637 q637 0 1 0 0 (@Eq.refl Bool true) q634 q639 q644
   have q646 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q5) q635
   have q647 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q646 rfl
   have q648 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q29 _ _ _ 1 1 q592
   have q649 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q648 rfl
   let q650 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 2) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))
   have q651 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q636 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q650)
   have q652 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q647 q649 q651
   have q653 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q654 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q650)
   have q655 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q650)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨2, 0, 0⟩) q635)
   have q656 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q654 q653 q655
   have q657 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q644 q652 q656
   have q658 := Tropic.X.NF.mul _ q30 q30 q31 _ _ _ (Tropic.Op.powTwo q5 q30) q639 q639 q657
   have q659 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q641 rfl
   have q660 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q650
   have q661 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q660 rfl
   have q662 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q640 q661 q654
   have q663 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q662 q659 q655
   have q664 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q648 rfl
   have q665 := @Cash.Proof.preB _ (Tropic.X.NF.setup q5) q29 _ _ _ 1 2 q592
   have q666 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q665 rfl
   have q667 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) q636 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
   have q668 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q647 q666 q667
   have q669 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q636) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q650)
   have q670 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q668 q664 q669
   have q671 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q672 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨3, 0, 0⟩) q650)
   have q673 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q671 q672
   have q674 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q675 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨3, 0, 0⟩) q635)
   have q676 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q674 q675
   have q677 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨3, 0, 0⟩) q650)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5)
     (⟨3, 0, 0⟩) q635))
   have q678 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q673 q676 q677
   have q679 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ q663 q670 q678
   have q680 := Tropic.X.NF.mul _ _ _ _ _ _ _ (Tropic.Op.powSplit q5 q30 1 2) q645 q658 q679
   have q681 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q682 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q683 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q681 q682 q148
   have q684 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨3, 0, 0⟩) (⟨0, 3, 0⟩) rfl
   have q685 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q686 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q685 q684 q148
   have q687 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q683 q686 q148
   have q689 := Tropic.X.D.good q5 true q8 false q29 q636 (Tropic.X.NF.atom q5 q29) (trop_hnatCast (HFinset.card (queue repeats)))
   have q690 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q641 rfl
   have q691 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨2, 0, 0⟩) (⟨0, 3, 0⟩) (⟨0, 1, 0⟩) rfl
   have q692 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q635)
   have q693 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q691 q692
   have q694 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 3, 0⟩) q650)) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q635))
   have q695 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q693 q694
   have q697 := Tropic.X.D.good _ true q8 false _ _ (@Tropic.X.NF.mul q5 q29 q29 q39 q636 q636 _ rfl (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q29) q649) (Tropic.Step.square q5 q29 q39 rfl)
   have q698 := Tropic.X.NF.mul _ q29 _ (Tropic.Op.mul q5 q29 q31) _ _ _ rfl (Tropic.X.NF.atom q5 q29) q658 q670
   have q699 := Tropic.Step.square q5 q30 q31 (Tropic.Op.powTwo q5 q30)
   have q700 := Tropic.Step.prod_sign q5 q29 q31 (Tropic.Op.mul q5 q29 q31) rfl false false (trop_hnatCast (HFinset.card (queue repeats))) q699
   have q701 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨3, 0, 0⟩) q650) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) q636)
   have q702 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q671 q701
   have q703 := Tropic.X.D.plus _ _ _ _ _ _ q697 (Tropic.X.D.good _ _ q8 false _ _ q698 q700) q702
   have q704 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))
   have q705 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨0, 3, 0⟩) (⟨3, 0, 0⟩) rfl
   have q706 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q705 q704
   have q707 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q708 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q29 (nat_lit 3) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q709 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q708 q707 q148
   have q710 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q706 q709 q704
   have q711 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q714 := fun (q624 : ¬Tropic.Promo q5 true q8 q33) => have q688 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q680 q624) q687 :); have q696 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q689 q690) q688 q695 :); have q712 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q696 q703 q710) (Tropic.X.NF.one q5) q711 :);
     (Tropic.Step.cmp_link q5 q10 q7 q8 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Step.sign_zero _ _ q633 q712) :)
   have q715 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q714)
   have q718 := fun (q623 : ¬Tropic.Cmp q5 q55 q32 q30) => have q716 := (Tropic.X.D.small q5 false q32 false q30 q637 q639 q623 :); have q717 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q5 q30 1 2)
     (Tropic.X.D.donePos _ _ _ _ q716 q645) :); (Tropic.Step.cmp_link _ q55 _ _ q715 q11 q717 :)
   have q721 := fun (q719 : Tropic.Good q5 false false q32) => have q720 := (Tropic.Step.prod_left _ _ _ _ (Tropic.Op.powSplit q5 q30 1 2) q719 :); (Tropic.Step.cmp_link _ q55 _ _ q715 q11 q720 :)
   have q722 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q718) q721
   have q723 := Tropic.Step.prod_nz q5 q30 q30 q31 (Tropic.Op.powTwo q5 q30) q722 q722
   have q724 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 24 q30 237 rfl rfl
   have q725 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 25 q31 237 rfl rfl
   have q726 := Tropic.Mag.ofMul _ _ _ _ q724 _ _ q724 _ _ q725 (Tropic.Op.powTwo q5 q30) q723
   have q727 := Tropic.Mag.ofUnit _ _ q214 _ (Tropic.Mag.negUnit _ _ _ q726)
   have q730 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q214 _ (@Tropic.Mag.ofMul q5 _ q32 _ (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q31 _ q725 q33 _ (@Tropic.spot_intro q5 _ 27 q33 237 rfl rfl)
     (Tropic.Op.powSplit q5 q30 1 2) (@Tropic.Step.cmp_link q5 q55 q8 q33 q715 q11))) 2
   have q731 := @rise _ _ _ _ _ qi2 qi3 qi4 pos z (queue repeats)
   have q735 := fun (q733 : Tropic.Good q5 false false q42) => @Iff.mp (0 < q42) (¬Tropic.Good q5 true true q42) (Tropic.Op.ltNot q5 q130 q42) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q42 true q733)
   have q738 := fun (q736 : Tropic.Good q5 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q736)
   have q743 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 36 q42 237 rfl rfl
   have q744 := @Iff.mp _ (¬Tropic.Cmp q5 q55 q42 q8) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q745 := Tropic.checked q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice) (Tropic.fork q5 3
                                        (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h => q19) (Tropic.fork q5 9
                                        (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h => Tropic.Step.cost q5 q6))
                                        (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22) (Tropic.fork q5 18 (fun h => q24) fun h =>
                                        q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25 (Tropic.fork q5 23 (fun h => q27 ^ 2)
     (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37) (Tropic.fork q5 30 (fun h => q38) fun h => q29))
     (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h => q42) fun h => q43)) (Tropic.fork q5 38 (fun h =>
     q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48)) (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45
     (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 237 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 237 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 237 36))))) 237 rfl rfl
   have q747 := fun (q732 : Tropic.Cmp q5 q55 q14 q8) => have q739 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 237 rfl rfl) _ _ q54 q732 q738 (Tropic.Mag.rootMark q5 q55) :); have q740 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 _ q55 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q739 :); have q741 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 237 rfl rfl) _ q740 (@Tropic.checked q5 _ _ 237 rfl
     (@Eq.refl Bool true)) :); have q742 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 36 q42 237 rfl rfl) _ _ q54 (@And.right _ _ (@QS_cmp _)) q735 q741 :);
     have q746 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q743 q744 q11 _ q742 q745 :); (Tropic.Mag.finish _ _ q746 :)
   have q748 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 0 q14 237 rfl rfl
   have q749 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 2 (Scale.v locPrice) 237 rfl rfl
   have q750 := Tropic.Mag.weak _ _ _ q55 _ _ q748 _ _ q749 (Tropic.Step.cost_ub _ _ q747) q738 (Tropic.Mag.twoMark q5 q214)
   have q751 := Tropic.Mag.plus _ _ _ _ q750 _ (@Tropic.Mag.weak q5 _ q214 q42 _ _ q749 q8 _ q54 (@And.left _ _ (@QS_cmp _)) (@Tropic.Step.cmp_link q5 q55 q14 _ (Tropic.Step.cost_ub _ _ q747) q738) (@Tropic.Mag.leftMark q5 q214 q42 q18
     (@Tropic.Mag.leftMark q5 q214 _ q15 (Tropic.Mag.rootMark q5 q214))))
   have q752 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q214 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q751
   have q753 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 q14 237 rfl rfl) _ q752 (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true))
   have q754 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 23 (q27 ^ 2 :) 237 rfl rfl
   have q755 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 27 q33 237 rfl rfl
   have q758 := Tropic.Op.scaleMul q5 2 q36 q37 1 2 rfl (Tropic.Op.castRow q5 2)
   have q759 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q5) q159
   have q760 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q759 rfl
   have q761 := Tropic.X.NF.scale q5 q36 q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q159) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q159) 0 2 1 0 rfl q758 (Tropic.X.NF.atom q5 q36) q760
   have q763 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) q759 rfl
   have q767 := fun (q757 : Tropic.Good q5 false false q37) => have q762 := (Tropic.X.D.good q5 true q36 true q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q159) q761 (Tropic.Step.of_zero q5 q37 true q757) :);
     have q764 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q762 q763) (Tropic.X.NF.atom q5 q36) q196 :); have q765 := (Tropic.Step.prod_sign _ _ _ q207 rfl _ _ q764 (Classical.byContradiction q206) :);
     (Tropic.Step.prod_nz _ q36 q6 _ (@Eq.refl (Hy ℝ) q207) q203 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Step.sign_zero _ _ q208 q765) :)
   have q768 := Tropic.Mag.ofMul _ _ _ _ q490 _ _ (@Tropic.spot_intro q5 _ 29 q37 237 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 30 q38 237 rfl rfl) rfl (Tropic.Step.prod_nz q5 q34 q37 q38 rfl q362 q767)
   have q769 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q214 _ q768) 6
   have q774 := fun (q771 : ¬Tropic.Cmp q5 q55 q19 q18) => have q772 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q5 _ q19 _ q142 _ (@Tropic.X.D.negate q5 _ q19 _ _ (@Tropic.X.D.small q5 _ q19 _ q18 _
     (Tropic.X.NF.atom q5 q18) q771) q147) (Tropic.X.D.lack _ _ _ _ _ q146 q188) q190) (Tropic.X.NF.atom q5 q19) q143 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q158) q772 :)
   have q775 := Tropic.Mag.weak _ _ _ _ _ _ q183 _ _ q70 (Classical.byContradiction q774) q166 (Tropic.Mag.twoMark q5 q214)
   have q776 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q214 q55 q18 _ q70 _ _ q63 (Tropic.Step.cost_lb q5 q18) (Tropic.Step.cmp_z _ _ _ _ q66) (Tropic.Mag.twoMark q5 q214)) _ q775
   have q777 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q20 _ q176 q19 _ q183 (Tropic.Step.cost_ub _ _ q182) q172 (Tropic.Mag.twoMark q5 q214)) _ q210) _ q776
   have q778 := Tropic.Mag.forceMark _ _ _ _ _ q176 _ q777 (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true))
   have q779 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q176 q778) 6
   have q783 := @Iff.mp _ (Tropic.Cmp q5 q19 q26 q8) (@RTrop.grow G (nGoal G) (Ray.energy Z) 1) m
   have q804 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q214 _ (@Tropic.Mag.ofMul q5 _ q32 _ (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q31 _ q725 q33 _ q755 (Tropic.Op.powSplit q5 q30 1 2)
     (@Tropic.Step.cmp_link q5 q55 q8 q33 q715 q11))) 4
   have q808 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 31 q29 237 rfl rfl
   have q809 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 32 q39 237 rfl rfl
   have q817 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨0, 3, 0⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q818 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q650)
   have q819 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q817 q818
   have q820 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨0, 3, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q821 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q635)
   have q822 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q708 q820 q821
   have q823 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q650)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q635)
   have q824 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q819 q822 q823
   have q826 := Tropic.X.D.good _ _ q39 _ q8 _ (Tropic.X.NF.one q5) q633
   have q827 := Tropic.X.D.good q5 true q39 false q29 q636 (Tropic.X.NF.atom q5 q29) (trop_hnatCast (HFinset.card (queue repeats)))
   have q828 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) q626 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q635)
   have q829 := Tropic.X.D.plus _ _ _ _ _ _ q826 (Tropic.X.D.scale _ _ _ _ _ _ _ _ q827 q690) q828
   have q830 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q831 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q650)
   have q832 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q681 q831
   have q833 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q650)
   have q834 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q832 q830 q833
   have q835 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q850 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q641 rfl
   have q851 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q853 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 2, 0⟩) q635) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q650)
   have q855 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q818 q823
   have q857 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q858 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q711 q835 q148
   have q859 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q858 q857 q148
   have q875 := fun (q868 : ¬Tropic.Cmp q5 q55 q37 q36) => have q869 := (Tropic.X.D.small q5 false q37 false q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q159) (Tropic.X.NF.atom q5 q36) q868 :);
     have q870 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q869 q760) q761 :); have q871 := (Tropic.X.D.good q5 true q36 true q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q159) q761
     (Tropic.Step.of_zero q5 q37 true q870) :); have q872 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q871 q763) (Tropic.X.NF.atom q5 q36) q196 :); have q873 := (Tropic.Step.prod_sign _ _ _ q207 rfl _ _ q872
     (Classical.byContradiction q206) :); (Tropic.Step.prod_nz _ q36 q6 _ (@Eq.refl (Hy ℝ) q207) q203 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Step.sign_zero _ _ q208 q873) :)
   have q876 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 29 q37 237 rfl rfl
   have q877 := Tropic.spot_intro q5 (({ base := 237, env := Tropic.fork q5 22 (Tropic.fork q5 10 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q14) fun h => q8) (Tropic.fork q5 2 (fun h => Scale.v locPrice)
                                           (Tropic.fork q5 3 (fun h => q17) fun h => q16))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 6 (fun h => q15) fun h => q20)) (Tropic.fork q5 8 (fun h =>
                                           q19) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 q18) fun h => q18)))) (Tropic.fork q5 16 (Tropic.fork q5 13 (Tropic.fork q5 11 (fun h => Q 510000000) (Tropic.fork q5 12 (fun h => q6) fun h =>
                                           Tropic.Step.cost q5 q6)) (Tropic.fork q5 14 (fun h => q7) (Tropic.fork q5 15 (fun h => Tropic.Step.cost q5 q7) fun h => q21))) (Tropic.fork q5 19 (Tropic.fork q5 17 (fun h => q22)
                                           (Tropic.fork q5 18 (fun h => q24) fun h => q25)) (Tropic.fork q5 20 (fun h => q26) (Tropic.fork q5 21 (fun h => q27) fun h => q28))))) (Tropic.fork q5 34 (Tropic.fork q5 28 (Tropic.fork q5 25
     (Tropic.fork q5 23 (fun h => q27 ^ 2) (Tropic.fork q5 24 (fun h => q30) fun h => q31)) (Tropic.fork q5 26 (fun h => q32) (Tropic.fork q5 27 (fun h => q33) fun h => q34))) (Tropic.fork q5 31 (Tropic.fork q5 29 (fun h => q37)
     (Tropic.fork q5 30 (fun h => q38) fun h => q29)) (Tropic.fork q5 32 (fun h => q39) (Tropic.fork q5 33 (fun h => q40) fun h => q41)))) (Tropic.fork q5 40 (Tropic.fork q5 37 (Tropic.fork q5 35 (fun h => q36) (Tropic.fork q5 36 (fun h =>
     q42) fun h => q43)) (Tropic.fork q5 38 (fun h => q44) (Tropic.fork q5 39 (fun h => Tropic.Step.cost q5 q45) fun h => q45))) (Tropic.fork q5 43 (Tropic.fork q5 41 (fun h => q10) (Tropic.fork q5 42 (fun h => q47) fun h => q48))
     (Tropic.fork q5 44 (fun h => q49) (Tropic.fork q5 45 (fun h => q51) fun h => q52))))) } : (Tropic.Basis q5)) :) 35 q36 237 rfl rfl
   have q878 := Tropic.Mag.weak _ _ _ _ _ _ q876 _ _ q877 (Classical.byContradiction q875) q767 (Tropic.Mag.twoMark q5 q214)
   have q889 := fun (q886 : ¬Tropic.Good q5 true false q32) => have q887 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.powSplit q5 q30 1 2) true false (Tropic.Step.sign_cover _ _ q886) q699 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q714) q887 :)
   have q890 := Tropic.X.D.good _ _ q30 _ _ _ q645 (Classical.byContradiction q889)
   let q891 := Tropic.Op.mul q5 q29 q30
   have q892 := Tropic.Step.prod_sign q5 q29 q30 q891 (@Eq.refl (Hy ℝ) q891) false false (trop_hnatCast (HFinset.card (queue repeats))) (Tropic.X.D.donePos _ _ _ _ q890 q639)
   have q893 := @Cash.Proof.preL _ (Tropic.X.NF.setup q5) q34 _ _ _ 1 q759
   have q894 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q5) _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q893 rfl
   have q895 := Tropic.X.NF.mul q5 q34 q37 q38 q348 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) q159) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q34
     (nat_lit 1) q159)) (@Eq.refl (Hy ℝ) q38) (Tropic.X.NF.atom q5 q34) q761 q894
   have q897 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q34 (nat_lit 1) q159) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q898 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) q636
   have q899 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q34 (nat_lit 1) q159) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q900 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q899 q898
   have q901 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q5 q29 q38) (Tropic.X.NF.atom q5 q29) q895 q900
   have q902 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q29 q38)) (Tropic.Op.leSub q5 q29 q38) (card_bound (queue repeats))
   have q903 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q5) q635 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q904 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q899 q903 q148
   have q905 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q29 _ _ _ q901 q902) q904
   have q906 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q635)
   have q907 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q899 q906
   have q922 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q36 q18) (@QN_cast _))
   have q923 := @Cash.Proof.both _ (Tropic.X.NF.setup q5) _ _ _ _ _ _ _ q155 q194 q148
   have q924 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q36 _ _ _ q162 q922) q923
   have q926 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q141)
   have q927 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q147 q926
   have q928 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q141) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q159)
   have q929 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q927 q928
   have q930 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q5) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨0, 1, 0⟩) q159)
   have q931 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q5) _ _ _ _ _ q143 q930
   have q938 := Tropic.Mag.forceMark _ _ _ _ _ q230 _ (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q17 _ q230 q16 _ q285 (Tropic.Step.cost_ub _ _ q284) q226 q67) _
     (Tropic.Mag.marked _ _ _ _ _ q74 q73)) _ (@Tropic.Mag.plus q5 _ q56 _ q77 _ (@Tropic.Mag.weak q5 _ q56 q55 q16 _ q285 q15 _ q80 (Classical.byContradiction q302) q278 q67))) (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true))
   have q942 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.ofMul q5 _ q32 _ (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q31 _ q725 q33 _ q755 (Tropic.Op.powSplit q5 q30 1 2)
     (@Tropic.Step.cmp_link q5 q55 q8 q33 q715 q11))) 2
   have q943 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 _ q56 q55 q14 _ q748 _ _ q749 (Tropic.Step.cost_ub _ _ q747) q738 q67) _ (@Tropic.Mag.weak q5 _ q56 q42 _ _ q749 q8 _ q54 (@And.left _ _ (@QS_cmp _))
     (@Tropic.Step.cmp_link q5 q55 q14 _ (Tropic.Step.cost_ub _ _ q747) q738) (@Tropic.Mag.rightMark q5 q56 q55 q42 (@Tropic.Mag.leftMark q5 q56 _ q18 q62)))
   have q944 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q56 _ (@Tropic.Mag.negUnit q5 _ _ (@Tropic.Mag.ofOne q5 _ _ q54))) _ q943
   have q945 := Tropic.Mag.forceMark _ _ _ _ _ q748 _ q944 (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true))
   have q948 := Tropic.Mag.forceMark _ _ _ _ _ q176 _ (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q20 _ q176 q19 _ q183 (Tropic.Step.cost_ub _ _ q182) q172 q67) _ q64) _
     (@Tropic.Mag.plus q5 _ q56 _ q68 _ (@Tropic.Mag.weak q5 _ q56 q55 q19 _ q183 q18 _ q70 (Classical.byContradiction q774) q166 q67))) (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true))
   have q963 := fun (q1 : ¬AlmostLE (ruby G) q2 0) => have q221 := (fun (q220 : ¬Grow (ruby G) 1 (max (q2 - 0) 0)) => q1 (@Iff.mpr _ _ (@Iff.refl _) q220) :); have q222 := (@Iff.mp _ (Tropic.Cmp q5 q16 q8 q22) (@RTrop.grow G _ _ _)
     (Classical.byContradiction q221) :); have q306 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q222 q11 q305 :); have q314 := (fun (q309 : ¬Tropic.Cmp q5 q55 q22 q310) =>
     have q313 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.small _ false _ false _ _ q312 q309) (Tropic.X.NF.atom q5 q22) :); (Tropic.Step.cmp_link _ _ _ _ q222 q11 q313 :) :); have q317 := (fun (q315 : @Not (@Tropic.Good q5 false false
     (@Tropic.Op.sub q5 q22 (@HSub.hSub (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) (NSA.Obj.El (NSA.fixed ℝ)) _ q40 (@Scale.R.val G 0))))) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q314)
     (Tropic.Step.cmp_link _ _ _ _ q222 q11) (@Tropic.Op.maxComp q5 _ q130 q315) :); have q318 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q317) :); have q329 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.good _ _ q22 _ _ _ q326 q318) q328 :); have q341 := (fun (q308 : ¬Tropic.Promo q5 true q22 q40) => have q330 := (Tropic.X.D.lack q5 q22 true q40 q320 (Tropic.X.NF.atom q5 q40) q308 :);
     have q334 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q330 q331) q329 q333 :); have q336 := (Tropic.X.D.doneNeg _ _ _ _ _ q334 (Tropic.X.NF.atom q5 q22) q335 :); have q337 := (Tropic.X.D.good _ _ q310 _ _
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q22 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5)))) (Tropic.X.NF.atom q5 q22) q336 :);
     have q338 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q337 q327) q312 q335 :); have q339 := (Tropic.Step.sign_zero _ q310 (@Tropic.Op.maxY q5 _ q130) q338 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q314) (Tropic.Step.cmp_link _ _ _ _ q222 q11) q339 :) :); have q342 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q341) :); have q343 := (Tropic.Step.cmp_link _ q55 _ _ q342
     (Tropic.Step.cmp_link _ _ _ _ q222 q11) :); have q365 := (fun (q363 : ¬Tropic.Good q5 true false q40) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q341) (Tropic.Step.sign_cover _ _ q363) :);
     have q366 := (Tropic.Step.prod_sign q5 q40 q34 q41 (@Eq.refl (Hy ℝ) q41) false false (Classical.byContradiction q365) (trop_hnatCast (QN 509700000)) :); have q487 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _
     (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q222 q11 q486 :); have q488 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q454 _ (@Tropic.Mag.ofOne q5 _ _ q54)) _ q487 :);
     have q492 := (Tropic.Mag.ofMul _ _ _ _ q489 _ _ q490 _ _ q491 (@Eq.refl (Hy ℝ) q41) (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) :); have q493 := (Tropic.Mag.ofUnit _ _ q454 _ (Tropic.Mag.negUnit _ _ _ q492) :);
     have q494 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 _ q454 q15 q8 _ q54 q6 _ q91 q87 q11) _ q493 :); have q499 := (fun (q382 : Tropic.Promo q5 true q41 q48) => have q483 := (fun (q464 : ¬Tropic.Cmp q5 q55 q48 q47) =>
     have q473 := (Tropic.X.D.small q5 true q48 true q47 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q5))))
     (Tropic.X.NF.atom q5 q47) q464 :); have q480 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q473 q474) q472 q479 :); (Tropic.Step.promo_sign _ _ _ _ q382 (Tropic.X.D.doneNeg _ _ _ _ _ q480 q381 q481) :) :);
     have q484 := (Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q382) (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) :); have q485 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q483) q484 :);
     have q495 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q454 _ (@Tropic.Mag.weak q5 _ q454 q55 q22 _ (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q40 _ q489 q342 (Tropic.Step.cmp_link _ _ _ _ q222 q11)
     (Tropic.Mag.twoMark q5 q454)) _ (@Tropic.Mag.weak q5 _ q454 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q454))) _ (@Tropic.Mag.plus q5 _ q454 _
     (@Tropic.Mag.weak q5 _ q454 q55 q41 _ q491 q48 _ (@Tropic.spot_intro q5 _ 43 q48 237 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q382) (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) (Tropic.Mag.twoMark q5 q454)) _
     (@Tropic.Mag.weak q5 _ q454 q55 q48 _ (@Tropic.spot_intro q5 _ 43 q48 237 rfl rfl) q47 _ (@Tropic.spot_intro q5 _ 42 q47 237 rfl rfl) (Classical.byContradiction q483) q484 (Tropic.Mag.twoMark q5 q454))) :);
     have q496 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q488 _ q494) _ q495 :); have q497 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 42 q47 237 rfl rfl) _ _ q54 q463 q485 _ q496
     (@Tropic.checked q5 _ _ 237 rfl rfl) :); have q498 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q396 q460) q497 :); (Tropic.Mag.finish _ _ q498 :) :); have q502 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q5 q41 true q48 q377 q381 q499) q501 :); have q546 := (fun (q517 : ¬Tropic.Cmp q5 (Scale.v G) q34 q8) => have q534 := (fun (q518 : Tropic.Cmp q5 q55 q34 q6) =>
     have q530 := (Tropic.Mag.weak _ _ _ _ _ _ q490 _ _ q91 q518 (Tropic.Step.cmp_z _ _ _ _ q517) (@Tropic.Mag.leftMark q5 _ q55 q6 (@Tropic.Mag.leftMark q5 _ _ q7 (@Tropic.Mag.leftMark q5 _ _ _ q519))) :);
     have q531 := (Tropic.Mag.plus _ _ _ _ q528 _ (Tropic.Mag.plus _ _ _ _ q529 _ q530) :); have q532 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q490 q517 q11 _ q531 (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q526 q532) :) :); have q535 := (Tropic.X.D.small q5 true q34 true q6 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q345) (Tropic.X.NF.atom q5 q6) q534 :);
     have q542 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q535 q536) q539 q541 :); have q543 := (Tropic.X.D.doneNeg _ _ _ _ _ q542 (Tropic.X.NF.atom q5 q34) q355 :); have q544 := (Tropic.Step.prod_sign _ _ _ q41 rfl _ _
     (Classical.byContradiction q365) q543 :); (Tropic.Step.prod_nz _ q40 q34 _ (@Eq.refl (Hy ℝ) q41) q343 (Tropic.Step.cmp_z _ _ _ _ q517) (Tropic.Step.sign_zero _ _ q366 q544) :) :); have q547 := (Tropic.Op.impApp _ _
     (@Scale.res_approx G q34) (Classical.byContradiction q546) :); have q548 := (@Iff.mp _ (¬Tropic.Cmp q5 (Scale.v G) q8 q51) (@Iff.refl _) q547 :); have q556 := (fun (q516 : Tropic.Promo q5 true q41 q52) => have q551 := (fun
     (q549 : Tropic.Good q5 false false q51) => Tropic.Step.cmp_link _ q55 _ _ (Tropic.Step.promo_cmp _ _ _ _ q516) (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) (Tropic.Step.prod_right q5 q40 q51 q52 rfl q549) :);
     have q552 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 _ q134 q15 q8 _ q54 q6 _ q91 q87 q11) _ (@Tropic.Mag.ofUnit q5 _ q134 _ (@Tropic.Mag.ofMul q5 _ q40 _ q489 q51 _ (@Tropic.spot_intro q5 _ 45 q51 237 rfl rfl) q52 _
     (@Tropic.spot_intro q5 _ 46 q52 237 (@Eq.refl (Hy ℝ) q52) rfl) (@Eq.refl (Hy ℝ) q52) (@Tropic.Step.cmp_link q5 q55 q41 q52 (Tropic.Step.promo_cmp _ _ _ _ q516) (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362)))) :);
     have q553 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ q134 _ (Tropic.Mag.negUnit _ _ _ q492)) _ (@Tropic.Mag.plus q5 _ q134 _ (@Tropic.Mag.weak q5 _ q134 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361)
     (Tropic.Step.cmp_z _ _ _ _ q87) q136) _ (@Tropic.Mag.weak q5 _ q134 q55 q41 _ q491 q52 _ (@Tropic.spot_intro q5 _ 46 q52 237 (@Eq.refl (Hy ℝ) q52) rfl) (Tropic.Step.promo_cmp _ _ _ _ q516)
     (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) q136)) :); have q554 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 45 q51 237 rfl rfl) _ _ q54 q548 q551 _ (Tropic.Mag.plus _ _ _ _ q552 _ q553)
     (@Tropic.checked q5 _ _ 237 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q554) :) :); have q559 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q515 q556) q558 :); have q572 := (fun
     (q307 : ¬Tropic.Promo q5 true q41 q24) => have q564 := (Tropic.X.D.lack q5 q41 true q24 q376 (Tropic.X.NF.atom q5 q24) q307 :); have q567 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q564 q465)
     (Tropic.X.D.plus _ _ _ _ _ _ q502 q559 q563) q566 :); have q570 := (Tropic.Step.sign_zero _ _ q366 (Tropic.X.D.doneNeg _ _ _ _ _ q567 q568 q569) :); (Tropic.Step.prod_nz _ q40 q34 _ (@Eq.refl (Hy ℝ) q41) q343 q362 q570 :) :);
     have q573 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q572) :); have q574 := (Tropic.Step.cmp_link _ q55 _ _ q573 (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) :); have q575 := (Tropic.Step.prod_nz q5 q24 q24 q25
     (Tropic.Op.powTwo q5 q24) q574 q574 :); have q578 := (Tropic.Mag.ofMul _ _ _ _ q576 _ _ q576 _ _ q577 (Tropic.Op.powTwo q5 q24) q575 :); have q579 := (Tropic.Mag.ofUnit _ _ q214 _ (Tropic.Mag.negUnit _ _ _ q578) :);
     have q580 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q306 8) _ (Tropic.Mag.times _ _ _ _ q579 4) :); have q581 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.ofUnit q5 _ q214 _
     (@Tropic.Mag.ofOne q5 _ _ q54)) 6) _ q580 :); have q610 := (fun (q582 : ¬Tropic.Cmp q5 q55 q25 q28) => have q590 := (Tropic.X.D.small q5 true q25 true q28 q585 q589 q582 :); have q606 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q590 q591) q603 q605 :); have q608 := (Tropic.Step.sign_zero _ _ q583 (Tropic.X.D.doneNeg _ _ _ _ _ q606 q595 q607) :); (Tropic.Step.prod_nz q5 q24 q24 q25 (Tropic.Op.powTwo q5 q24) q574 q574 q608 :) :);
     have q611 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q610) q575 :); have q615 := (Tropic.Mag.ofMul _ _ _ _ q612 _ _ q613 _ _ q614 (@Eq.refl (Hy ℝ) q28) q611 :); have q616 := (Tropic.Mag.times _ _ _ _
     (Tropic.Mag.ofUnit _ _ q214 _ q615) 4 :); have q619 := (fun (q617 : Tropic.Good q5 false false q27) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q610) q575 (Tropic.Step.prod_right q5 q26 q27 q28 rfl q617) :);
     have q620 := (Tropic.Step.prod_nz q5 q27 q27 (q27 ^ 2 :) (Tropic.Op.powTwo q5 q27) q619 q619 :); have q621 := (Tropic.Mag.ofMul _ _ _ _ q613 _ _ q613 _ _ (@Tropic.spot_intro q5 _ 23 _ 237 rfl rfl) (Tropic.Op.powTwo q5 q27) q620 :);
     have q622 := (Tropic.Mag.ofUnit _ _ q214 _ (Tropic.Mag.negUnit _ _ _ q621) :); have q728 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q622 2) _ q727 :); have q729 := (Tropic.Mag.plus _ _ _ _ q581 _
     (Tropic.Mag.plus _ _ _ _ q616 _ q728) :); have q756 := (Tropic.Mag.weak _ _ _ _ _ _ q754 _ _ q755 q731 q620 q753 :); have q770 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q756 2) _ q769 :); have q782 := (fun
     (q780 : Tropic.Good q5 false false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q610) q575 (Tropic.Step.prod_left q5 q26 q27 q28 rfl q780) :); have q784 := (Tropic.Mag.weak _ _ _ _ _ _ q612 _ _ q54 q783 q782 q778 :);
     have q785 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q19 _ q183 q20 _ q176 (@Tropic.Step.cost_lb q5 q19) q166 (Tropic.Mag.twoMark q5 q214)) 6) _ (Tropic.Mag.times _ _ _ _ q784 4) :);
     have q786 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q730 _ q770) _ (Tropic.Mag.plus _ _ _ _ q779 _ q785) :); have q789 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.ofUnit q5 _ q214 _
     (@Tropic.Mag.ofOne q5 _ _ q54)) 9) _ (Tropic.Mag.times _ _ _ _ q306 8) :); have q790 := (Tropic.Mag.plus _ _ _ _ q789 _ (@Tropic.Mag.plus q5 _ q214 _ (Tropic.Mag.times _ _ _ _ q579 4) _ q616) :);
     have q791 := (Tropic.Mag.plus _ _ _ _ q790 _ (@Tropic.Mag.plus q5 _ q214 _ q728 _ (@Tropic.Mag.plus q5 _ q214 _ q730 _ (Tropic.Mag.times _ _ _ _ q756 2))) :); have q792 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.ofUnit q5 _ q214 _ (Tropic.Mag.negUnit _ _ _ q492)) 8) _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q32 _ (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q30 _ q724 (Classical.byContradiction q718) q721
     (Tropic.Mag.twoMark q5 q214)) 2) :); have q793 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q214 _ (Tropic.Mag.times _ _ _ _ q784 4) _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.strong q5 _ q214 q15 q8 _ q54 q6 _ q91 q87 q11) 7)) _ q792 :); have q794 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q22 _
     (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q40 _ q489 q342 (Tropic.Step.cmp_link _ _ _ _ q222 q11) (Tropic.Mag.twoMark q5 q214)) 8) _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q25 _ q577 q28 _ q614
     (Classical.byContradiction q610) q575 (Tropic.Mag.twoMark q5 q214)) 4) :); have q799 := (fun (q788 : Tropic.Cmp q5 q55 q31 q8) => have q795 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q214)) 8) _ (@Tropic.Mag.plus q5 _ q214 _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q41 _ q491 q24 _ q576 q573 (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) (Tropic.Mag.twoMark q5 q214)) 8) _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q31 _ q725 q8 _ q54 q788 q723 (Tropic.Mag.twoMark q5 q214)) 3)) :); have q796 := (Tropic.Mag.plus _ _ _ _ q793 _ (Tropic.Mag.plus _ _ _ _ q794 _ q795) :);
     have q797 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ (Tropic.Mag.plus _ _ _ _ q791 _ q796) (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true)) :); have q798 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q213 q219) q797 :); (Tropic.Mag.finish _ _ q798 :) :); have q800 := (Tropic.X.D.small _ true _ true q8 _ (Tropic.X.NF.one q5) q799 :); have q802 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.ofUnit q5 _ q214 _ (@Tropic.Mag.ofOne q5 _ _ q54)) 6) _ (@Tropic.Mag.times q5 _ q214 _ q306 4) :); have q803 := (Tropic.Mag.plus _ _ _ _ q802 _ (@Tropic.Mag.plus q5 _ q214 _ (@Tropic.Mag.times q5 _ q214 _ q579 2) _
     (@Tropic.Mag.times q5 _ q214 _ (Tropic.Mag.ofUnit _ _ q214 _ q615) 2)) :); have q805 := (Tropic.Mag.plus _ _ _ _ q804 _ (@Tropic.Mag.plus q5 _ q214 _ q756 _ (@Tropic.Mag.times q5 _ q214 _ q784 2)) :);
     have q806 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q214 _ q622 _ (@Tropic.Mag.times q5 _ q214 _ q727 2)) _ q805 :); have q813 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q32 _
     (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q30 _ q724 (Classical.byContradiction q718) q721 (Tropic.Mag.twoMark q5 q214)) 4) _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q22 _
     (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q40 _ q489 q342 (Tropic.Step.cmp_link _ _ _ _ q222 q11) (Tropic.Mag.twoMark q5 q214)) 4) :); have q814 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.ofUnit q5 _ q214 _ (Tropic.Mag.negUnit _ _ _ q492)) 4) _ q813 :); have q848 := (fun (q801 : Tropic.Cmp q5 q55 q31 q29) => have q807 := (Tropic.Step.prod_nz q5 q29 q29 q39 rfl (Tropic.Step.cmp_link _ _ _ _ q801 q723)
     (Tropic.Step.cmp_link _ _ _ _ q801 q723) :); have q810 := (Tropic.Mag.ofMul _ _ _ _ q808 _ _ q808 _ _ q809 (@Eq.refl (Hy ℝ) q39) q807 :); have q811 := (Tropic.Mag.ofUnit _ _ q214 _ (Tropic.Mag.negUnit _ _ _ q810) :);
     have q812 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.strong q5 _ q214 q15 q8 _ q54 q6 _ q91 q87 q11) 3) _ (Tropic.Mag.times _ _ _ _ q811 3) :); have q839 := (fun (q815 : ¬Tropic.Cmp q5 q55 q39 q33) =>
     have q816 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q680 q815) q687 :); have q825 := (Tropic.X.D.plus _ _ _ _ _ _ q816 (Tropic.X.D.good _ _ q39 false _ _ q698 q700) q824 :);
     have q836 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q829 q825 q834) (@Tropic.X.NF.mul q5 q29 q29 q39 q636 q636 _ (@Eq.refl (Hy ℝ) q39) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q29) q649) q835 :);
     have q837 := (Tropic.Step.sign_zero _ _ (Tropic.Step.square q5 q29 q39 rfl) q836 :); (Tropic.Step.prod_nz _ q29 q29 _ rfl (Tropic.Step.cmp_link _ _ _ _ q801 q723) (Tropic.Step.cmp_link _ _ _ _ q801 q723) q837 :) :);
     have q840 := (Tropic.Mag.weak _ _ _ _ _ _ q809 _ _ q755 (Classical.byContradiction q839) q807 (Tropic.Mag.twoMark q5 q214) :); have q841 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q31 _ q725 q29 _ q808 q801 q723 (Tropic.Mag.twoMark q5 q214)) 6) _ (Tropic.Mag.times _ _ _ _ q840 3) :); have q842 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q41 _ q491 q24 _ q576 q573 (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) (Tropic.Mag.twoMark q5 q214)) 4) _ q841 :); have q843 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 _ q214 _
     (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q25 _ q577 q28 _ q614 (Classical.byContradiction q610) q575 (Tropic.Mag.twoMark q5 q214)) 2) _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q214)) 4)) _ q842 :); have q844 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q812 _ q814) _ q843 :); have q845 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q803 _ q806) _ q844 :); have q846 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q845
     (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true)) :); have q847 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q219) q846 :); (Tropic.Mag.finish _ _ q847 :) :);
     have q849 := (Tropic.X.D.small q5 true q31 true q29 q636 (Tropic.X.NF.atom q5 q29) q848 :); have q862 := (fun (q787 : ¬Tropic.Cmp q5 q55 q31 q39) => have q852 := (Tropic.X.D.small _ true _ true _ _
     (@Tropic.X.NF.mul q5 q29 q29 q39 q636 q636 _ (@Eq.refl (Hy ℝ) q39) (Tropic.X.NF.atom q5 q29) (Tropic.X.NF.atom q5 q29) q649) q787 :); have q854 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q849 q850)
     (Tropic.X.D.negate _ _ _ _ _ q852 q851) q853 :); have q856 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q800 q681) q854 q855 :); have q860 := (Tropic.Step.sign_zero _ _ q699
     (Tropic.X.D.doneNeg _ _ _ _ _ q856 q658 q859) :); (Tropic.Step.prod_nz _ q30 q30 _ (Tropic.Op.powTwo q5 q30) q722 q722 q860 :) :); have q863 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q862) q723 :);
     have q864 := (Tropic.Mag.ofMul _ _ _ _ q808 _ _ q808 _ _ q809 (@Eq.refl (Hy ℝ) q39) q863 :); have q865 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q214 _ q864) 3 :); have q866 := (Tropic.Mag.plus _ _ _ _ q865 _
     (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.ofUnit q5 _ q214 _ (Tropic.Mag.negUnit _ _ _ q492)) 8) :); have q867 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q5 _ q214 q15 q8 _ q54 q6 _ q91 q87 q11) _ q866 :);
     have q879 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q878 6) _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q22 _ (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q40 _ q489 q342
     (Tropic.Step.cmp_link _ _ _ _ q222 q11) (Tropic.Mag.twoMark q5 q214)) 8) :); have q880 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q32 _
     (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q30 _ q724 (Classical.byContradiction q718) q721 (Tropic.Mag.twoMark q5 q214)) 2) _ q879 :); have q881 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q25 _ q577 q28 _ q614 (Classical.byContradiction q610) q575 (Tropic.Mag.twoMark q5 q214)) 4) _ (@Tropic.Mag.plus q5 _ q214 _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q5 q214)) 2) _ (@Tropic.Mag.times q5 _ q214 _
     (@Tropic.Mag.weak q5 _ q214 q55 q41 _ q491 q24 _ q576 q573 (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) (Tropic.Mag.twoMark q5 q214)) 8)) :); have q885 := (fun (q883 : Tropic.Good q5 false false q29) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q862) q723 (Tropic.Step.prod_left q5 q29 q29 q39 rfl q883) :); have q912 := (fun (q882 : ¬Tropic.Cmp q5 q55 q29 q38) => have q896 := (Tropic.X.D.small q5 true q29 true q38
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q5) q34 (nat_lit 1) q159)) q895 q882 :); have q908 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q896 q897) q905 q907 :); have q909 := (Tropic.X.D.doneNeg _ _ _ _ _ q908 (Tropic.X.NF.atom q5 q29) q707 :); have q910 := (Tropic.Step.prod_sign _ _ _ q891 rfl _ _ q909
     (Tropic.X.D.donePos _ _ _ _ q890 q639) :); (Tropic.Step.prod_nz q5 q29 q30 q891 (@Eq.refl (Hy ℝ) q891) q885 q722 (Tropic.Step.sign_zero _ _ q892 q910) :) :); have q913 := (Tropic.Mag.weak _ _ _ _ _ _ q808 _ _
     (@Tropic.spot_intro q5 _ 30 q38 237 rfl rfl) (Classical.byContradiction q912) q885 (Tropic.Mag.twoMark q5 q214) :); have q920 := (fun (q209 : Tropic.Cmp q5 q55 q36 q19) => have q914 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q913 6) _ (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q36 _ q877 q19 _ q183 q209 q203 (Tropic.Mag.twoMark q5 q214)) 6) :); have q915 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q5 _ q214 _ (@Tropic.Mag.weak q5 _ q214 q55 q31 _ q725 q39 _ q809 (Classical.byContradiction q862) q723 (Tropic.Mag.twoMark q5 q214)) 3) _ q914 :); have q916 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q867 _ q880) _ (Tropic.Mag.plus _ _ _ _ q881 _ q915) :); have q917 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q729 _ q786) _ q916 :);
     have q918 := (Tropic.Mag.forceOut _ _ _ _ _ _ q54 _ _ q91 q87 q11 _ q917 (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true)) :); have q919 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q219) q918 :);
     (Tropic.Mag.finish _ _ q919 :) :); have q921 := (Tropic.X.D.small q5 true q36 true q19 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q5) (⟨1, 0, 0⟩) q141) (Tropic.X.NF.atom q5 q19) q920 :); have q936 := (fun
     (q127 : ¬Tropic.Promo q5 true q36 q21) => have q925 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q146 q127) q149 :); have q932 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q921 q151)
     (Tropic.X.D.plus _ _ _ _ _ _ q924 q925 q929) q931 :); have q933 := (Tropic.X.D.doneNeg _ _ _ _ _ q932 (Tropic.X.NF.atom q5 q36) q196 :); have q934 := (Tropic.Step.prod_sign _ _ _ q207 rfl _ _ q933 (Classical.byContradiction q206) :);
     (Tropic.Step.prod_nz _ q36 q6 _ (@Eq.refl (Hy ℝ) q207) q203 (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Step.sign_zero _ _ q208 q934) :) :); have q937 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q936) :);
     have q939 := (Tropic.Mag.weak _ _ _ _ _ _ q54 _ _ (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q222 q11 q938 :); have q940 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q939 8) _ (@Tropic.Mag.times q5 _ q56 _
     (@Tropic.Mag.ofUnit q5 _ q56 _ (Tropic.Mag.negUnit _ _ _ q578)) 4) :); have q941 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.ofUnit q5 _ q56 _ q615) 4) _ (@Tropic.Mag.plus q5 _ q56 _
     (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.ofUnit q5 _ q56 _ (Tropic.Mag.negUnit _ _ _ q621)) 2) _ (@Tropic.Mag.ofUnit q5 _ q56 _ (Tropic.Mag.negUnit _ _ _ q726))) :);
     have q946 := (Tropic.Mag.weak _ _ _ _ _ _ q754 _ _ q755 q731 q620 q945 :); have q947 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q946 2) _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.ofUnit q5 _ q56 _ q768) 6) :);
     have q949 := (Tropic.Mag.weak _ _ _ _ _ _ q612 _ _ q54 q783 q782 q948 :); have q950 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.strong q5 _ q56 _ q21 _
     (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) q8 _ q54 q126 (Tropic.Step.cmp_link _ q55 _ _ q937 q203)) 5) _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.strong q5 _ q56 q15 q8 _ q54 q6 _ q91 q87 q11) 2) :);
     have q951 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q949 4) _ q950 :); have q952 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q942 _ q947) _ q951 :); have q953 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q940 _ q941) _ q952 :); have q954 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q37 _ q876 q36 _ q877 (Classical.byContradiction q875) q767 q67) 6) _
     (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q22 _ (@Tropic.spot_intro q5 _ 17 q22 237 rfl rfl) q40 _ q489 q342 (Tropic.Step.cmp_link _ _ _ _ q222 q11) q67) 8) :); have q955 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q32 _ (@Tropic.spot_intro q5 _ 26 q32 237 rfl rfl) q30 _ q724 (Classical.byContradiction q718) q721 q67) 2) _ q954 :); have q956 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.ofUnit q5 _ q56 _ q864) 3) _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.ofUnit q5 _ q56 _ (Tropic.Mag.negUnit _ _ _ q492)) 8)) _ q955 :);
     have q957 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q25 _ q577 q28 _ q614 (Classical.byContradiction q610) q575 q67) 4) _ (@Tropic.Mag.plus q5 _ q56 _ (@Tropic.Mag.times q5 _ q56 _
     (@Tropic.Mag.weak q5 _ q56 q55 q6 _ q91 q34 _ q490 (Classical.byContradiction q361) (Tropic.Step.cmp_z _ _ _ _ q87) q67) 2) _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q41 _ q491 q24 _ q576 q573
     (Tropic.Step.prod_nz q5 q40 q34 q41 rfl q343 q362) q67) 8)) :); have q958 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q29 _ q808 q38 _ (@Tropic.spot_intro q5 _ 30 q38 237 (@Eq.refl
     (Hy ℝ) q38) rfl) (Classical.byContradiction q912) q885 q67) 6) _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q36 _ q877 q21 _ (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) q937 q203 q67) 6) :);
     have q959 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 _ q56 _ (@Tropic.Mag.weak q5 _ q56 q55 q31 _ q725 q39 _ q809 (Classical.byContradiction q862) q723 q67) 3) _ q958 :); have q960 := (Tropic.Mag.plus _ _ _ _ q956 _
     (Tropic.Mag.plus _ _ _ _ q957 _ q959) :); have q961 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q5 _ 16 q21 237 rfl rfl) _ _ q54 q126 (Tropic.Step.cmp_link _ q55 _ _ q937 q203) _ (Tropic.Mag.plus _ _ _ _ q953 _ q960)
     (@Tropic.checked q5 _ _ 237 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q961) :)
   exact Classical.byContradiction q963)

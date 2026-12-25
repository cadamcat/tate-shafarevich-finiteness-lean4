-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Sampler

/-!
# Rectangle statistics on the multiplex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


def pickLane (z : Samples) (i : Slots) : Path :=
  relay (isnd i) (z (ifst i))

lemma pickLane_pair (z : Samples) (i : Keys) (q : GroupOnly) :
    pickLane z (ipair i q) = relay q (z i) := by (suffices qqq0 : ∀ (capture : ℕ) (capture_1 : Window) (i : ↥capture_1) (q : (↥capture_1 → Bool) ≃ (↥capture_1 → Bool))
                                                    (z : ↥capture_1 → Fin capture → (↥capture_1 → Bool) × Bool), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (i, q).2 (Equiv.refl Bool))) (z
                                                    (i, q).1) = DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr q (Equiv.refl Bool))) (z i) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     let qq9 := GermKit.U.standard Type
                                                     let qq13 := Packet Keys
                                                     let qq31 := Lane Keys lanes
                                                     let qq37 := ipair i q
                                                     let qq38 := isnd qq37
                                                     let qq39 := ifst qq37
                                                     have qq40 := @HEquiv.eval._proof_1 qq31 qq31 (relay qq38) (ieval z qq39)
                                                     have qq73 := @HEquiv.eval._proof_1 qq31 qq31 (relay q) (ieval z i)
                                                     have qq91 := fun (qq1 : ShelfModel.Stage) => have qq89 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (SlackN 690000000) qq2) => have qq87 := (fun (qq4 : ShelfModel.Sample → Window)
                                                       (qq5 : Rep qq1 payload qq4) => have qq85 := (fun (qq6 : Reidx qq1) (qq7 : (i : ShelfModel.Sample) → ↥(qq4 (qq6.run i))) (qq8 : Rep qq6.stage i qq7) =>
                                                       have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq6.run i))) (@Transfer.Prog.models_empty qq6.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq6.stage) (@Rep.reidx qq1 _ _ _ qq4 qq5 qq6))) :); have qq11 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq10 (@Transfer.tr_std qq6.stage Type Bool) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :);
                                                       have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq6.run i)) → Bool) (@Transfer.Prog.models_empty qq6.stage) qq12 :);
                                                       have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq6.run i)) → Bool) qq14 qq12 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 ≃ ρ.2) _ _ qq15 :); have qq84 := (fun (qq17 : Reidx qq6.stage) (qq18 : (i : ShelfModel.Sample) → (↥(qq4 (qq6.run (qq17.run i))) → Bool) ≃ (↥(qq4 (qq6.run (qq17.run i))) → Bool))
                                                       (qq19 : Rep qq17.stage q qq18) => have qq20 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => qq4 (qq6.run (qq17.run i)))
                                                       (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx (Rep.reidx qq5 qq6) qq17) :); have qq21 := (@Transfer.Prog.rep_readType qq17.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, qq4 (qq6.run (qq17.run i))⟩) qq20 :);
                                                       have qq22 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq6.run (qq17.run i)))) (@Transfer.Prog.models_empty qq17.stage) qq21 :);
                                                       have qq23 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq6.run (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx
                                                       (Rep.reidx qq3 qq6) qq17) :); have qq24 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq23 :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _
                                                       (fun i => Fin (qq2 (qq6.run (qq17.run i)))) (@Transfer.Prog.models_empty qq17.stage) qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4
                                                       (qq6.run (qq17.run i))) → Bool) (@Transfer.Prog.models_empty qq17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq9 _ _ _ _ qq22
                                                       (@Transfer.tr_std _ Type Bool))) :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq26 (@Transfer.tr_std qq17.stage Type Bool) :);
                                                       have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq27 :); have qq29 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (ProdObj qq13 Bit) _ (fun i => (↥(qq4
                                                       (qq6.run (qq17.run i))) → Bool) × Bool) qq25 qq28 :); have qq30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq29 :); have qq32 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) qq9 _ qq31 _ (fun i => Fin (qq2 (qq6.run (qq17.run i))) → (↥(qq4 (qq6.run (qq17.run i))) → Bool) × Bool) qq22 qq30 :); have qq33 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       ρ.1.2 → ρ.2) _ _ qq32 :); have qq83 := (fun (qq34 : Reidx qq17.stage) (qq35 : (i : ShelfModel.Sample) → ↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Fin (qq2 (qq6.run (qq17.run
                                                       (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool) (qq36 : Rep qq34.stage z qq35) => have qq41 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _
                                                       (HFin lanes) _ (fun i => Fin (qq2 (qq6.run (qq17.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq6) qq17) qq34))) :); have qq42 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq6.run (qq17.run (qq34.run i))))) (@Transfer.Prog.models_empty qq34.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                       (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq5 qq6) qq17) qq34))) :);
                                                       have qq43 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq42 (@Transfer.tr_std qq34.stage Type Bool) :); have qq44 := (Transfer.Prog.rep_readType _
                                                       (fun ρ => ρ.1.2 → ρ.2) _ _ qq43 :); have qq45 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool)
                                                       (@Transfer.Prog.models_empty qq34.stage) qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq45 (@Transfer.tr_std qq34.stage Type Bool) :);
                                                       have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (ProdObj qq13 Bit) _ (fun i => (↥(qq4
                                                       (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool) qq41 qq47 :); have qq49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq48 :); have qq50 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) qq9 _ qq31 _ (fun i => Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool)
                                                       (@Transfer.Prog.models_empty qq34.stage) qq49 :); have qq51 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq31 _ (fun i => Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4
                                                       (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool) qq50 qq49 :); have qq52 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq6) qq17) qq34 :); have qq53 := (Transfer.Prog.models_push _
                                                       (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq6.run (qq17.run (qq34.run i)))) (@Transfer.Prog.models_empty qq34.stage) qq52 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ =>
                                                       Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq6.run (qq17.run (qq34.run i))))) qq53 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                                                       (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq5 qq6) qq17) qq34))) :); have qq55 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _
                                                       (fun i => ↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) qq45 qq44 :); have qq56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq55 :);
                                                       have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ GroupOnly _ (fun i => (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) ≃ (↥(qq4 (qq6.run (qq17.run
                                                       (qq34.run i)))) → Bool)) qq42 qq56 :); have qq58 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Keys _ i _ (fun i => qq7 (qq17.run (qq34.run i))) qq57 (Rep.reidx
                                                       (@Rep.reidx _ _ _ i qq7 qq8 qq17) qq34) :); have qq59 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) GroupOnly _ q _ (fun i => qq18 (qq34.run i)) qq58
                                                       (@Rep.reidx _ _ _ q qq18 qq19 qq34) :); have qq60 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Keys GroupOnly i q) _ qq59 :); have qq61 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) qq9 _ (HPerm qq13) _ (fun i => (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) ≃ (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool)) qq42 qq56 :);
                                                       have qq62 := (@Transfer.Prog.models_push qq34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Keys (HPerm qq13)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                       (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty Keys) (HPerm qq13)) qq37 (fun i => ⟨⟨PUnit.unit, ↥(qq4 (qq6.run (qq17.run
                                                       (qq34.run i))))⟩, (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) ≃ (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool)⟩) (fun i => (qq7 (qq17.run (qq34.run i)), qq18
                                                       (qq34.run i))) qq61 qq60 :); have qq63 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Keys (HPerm qq13) qq37) _ qq62 :); have qq64 := (@Transfer.Prog.models_push qq34.stage
                                                       ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm qq13) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) qq9
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) qq38 (fun i => ⟨⟨PUnit.unit, qq2 (qq6.run (qq17.run (qq34.run i)))⟩, ↥(qq4 (qq6.run (qq17.run
                                                       (qq34.run i))))⟩) (fun i => (qq7 (qq17.run (qq34.run i)), qq18 (qq34.run i)).2) qq54 qq63 :); have qq65 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes qq38) _ qq64 :);
                                                       have qq66 := (@Transfer.Prog.models_push qq34.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq31 qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                       (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty qq31) qq31) (relay qq38) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq6.run (qq17.run
                                                       (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩)
                                                       (fun i => Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq6.run (qq17.run (qq34.run i)))))) (Equiv.prodCongr (qq7 (qq17.run (qq34.run i)), qq18 (qq34.run i)).2
                                                       (Equiv.refl Bool))) qq51 qq65 :); have qq67 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Keys GroupOnly qq37) _ (@Transfer.Prog.models_push _ _ _ _ _ qq37 _ _ qq57 qq60) :);
                                                       have qq68 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq31 _ (fun i => Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run
                                                       (qq34.run i)))) → Bool) × Bool) qq42 qq49 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys qq31) _ z _ qq35 qq68 qq36 :);
                                                       have qq70 := (@Transfer.Prog.models_push qq34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Keys (Transfer.Prog.push
                                                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                       Type) qq9 Transfer.Prog.empty Keys) qq31) z) qq39 (fun i => ⟨⟨⟨PUnit.unit, ↥(qq4 (qq6.run (qq17.run (qq34.run i))))⟩, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run
                                                       (qq17.run (qq34.run i)))) → Bool) × Bool⟩, qq35 i⟩) (fun i => (qq7 (qq17.run (qq34.run i)), qq18 (qq34.run i)).1) qq69 qq67 :); have qq71 := (Transfer.Prog.rep_read _ _ _ _ _
                                                       (@ieval._proof_1 Keys qq31 z qq39) _ qq70 :); have qq72 := (@Transfer.Prog.models_push qq34.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) qq31
                                                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq31 qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty qq31) qq31) (relay qq38)) (ieval z qq39) (fun i => ⟨⟨⟨PUnit.unit, Fin (qq2 (qq6.run (qq17.run
                                                       (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run
                                                       (qq34.run i)))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq6.run (qq17.run (qq34.run i)))))) (Equiv.prodCongr (qq7 (qq17.run (qq34.run i)), qq18 (qq34.run i)).2
                                                       (Equiv.refl Bool))⟩) (fun i => qq35 i (qq7 (qq17.run (qq34.run i)), qq18 (qq34.run i)).1) qq66 qq71 :); have qq74 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes q) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ q _ _ qq54 (@Rep.reidx _ _ _ q qq18 qq19 qq34)) :); have qq75 := (@Transfer.Prog.models_push qq34.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                       (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq31 qq31) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                       Type) qq9 Transfer.Prog.empty qq31) qq31) (relay q) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩, Fin
                                                       (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq6.run (qq17.run
                                                       (qq34.run i)))))) (Equiv.prodCongr (qq18 (qq34.run i)) (Equiv.refl Bool))) qq51 qq74 :); have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys qq31 z i) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ i _ _ qq69 (Rep.reidx (@Rep.reidx _ _ _ i qq7 qq8 qq17) qq34)) :); have qq77 := (@Transfer.Prog.models_push qq34.stage
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) qq31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq31 qq31)
                                                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty qq31) qq31) (relay q)) (ieval z i) (fun i =>
                                                       ⟨⟨⟨PUnit.unit, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run (qq17.run (qq34.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq6.run (qq17.run (qq34.run i)))) → (↥(qq4 (qq6.run
                                                       (qq17.run (qq34.run i)))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq6.run (qq17.run (qq34.run i)))))) (Equiv.prodCongr (qq18 (qq34.run i)) (Equiv.refl Bool))⟩)
                                                       (fun i => qq35 i (qq7 (qq17.run (qq34.run i)))) qq75 qq76 :); have qq78 := (Transfer.tr_eq _ _ (pickLane z qq37) (HEquiv.eval (relay q) (ieval z i)) _ _
                                                       (Transfer.Prog.rep_read _ _ _ _ _ qq40 _ qq72) (Transfer.Prog.rep_read _ _ _ _ _ qq73 _ qq77) :); have qq81 := (fun (qq79 : ShelfModel.Sample) => qqq0 (qq2 (qq6.run (qq17.run
                                                       (qq34.run qq79)))) (qq4 (qq6.run (qq17.run (qq34.run qq79)))) (qq7 (qq17.run (qq34.run qq79))) (qq18 (qq34.run qq79)) (qq35 qq79) :); (Transfer.doneBase qq34.stage _
                                                       (Transfer.finish _ _ qq78 qq81) :) :); (Transfer.discharge _ _ Samples _ _ qq33 qq83 :) :); (Transfer.discharge _ _ GroupOnly _ _ qq16 qq84 :) :); (Transfer.discharge _ _ Keys _ _
                                                       (@Transfer.Prog.rep_readType qq1 _ _ _ _ (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ _ _ _ _ qq4 (@Transfer.Prog.models_empty qq1) qq5)) qq85 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                       (@Transfer.tr_std qq1 Type Window) qq87 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq89 :)
                                                     exact Transfer.doneClose _ _ qq91); clear z i q; intro capture capture i q z); rfl

set_option maxHeartbeats 4000000 in
lemma pickLane_move (z : Samples) (i : Slots) (g : Gate) :
    pickLane z (move (std g) i) = relay (compress g) (pickLane z i) := by (suffices q0 : ∀ (capture : ℕ) (capture_1 : Window) (i : ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)))
                                                                             (z : ↥capture_1 → Fin capture → (↥capture_1 → Bool) × Bool), Eq (α := Fin capture → (↥capture_1 → Bool) × Bool) (DFunLike.coe
                                                                             (F := (Fin capture → (↥capture_1 → Bool) × Bool) ≃ (Fin capture → (↥capture_1 → Bool) × Bool)) (β := fun (x : Fin capture → (↥capture_1 → Bool) × Bool) =>
                                                                             Fin capture → (↥capture_1 → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (DFunLike.coe
                                                                             (F := ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)) ≃ ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool))) (β := fun
                                                                             (x : ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool))) => ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool))) ((fun (g : Gate) => (Equiv.prodCongr
                                                                             (Equiv.refl ↥capture_1) (Equiv.mulLeft
                                                                             (Window.render capture_1 g)) : ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)) ≃ ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)))) g) i).2
                                                                             (Equiv.refl Bool))) (z (DFunLike.coe (F := ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)) ≃ ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)))
                                                                             (β := fun (x : ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool))) => ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool))) ((fun (g : Gate) =>
                                                                             (Equiv.prodCongr (Equiv.refl ↥capture_1) (Equiv.mulLeft
                                                                             (Window.render capture_1 g)) : ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)) ≃ ↥capture_1 × ((↥capture_1 → Bool) ≃ (↥capture_1 → Bool)))) g) i).1) : Fin capture → (↥capture_1 → Bool) × Bool)
                                                                             (DFunLike.coe (F := (Fin capture → (↥capture_1 → Bool) × Bool) ≃ (Fin capture → (↥capture_1 → Bool) × Bool)) (α := Fin capture → (↥capture_1 → Bool) × Bool)
                                                                             (β := fun (x : Fin capture → (↥capture_1 → Bool) × Bool) => Fin capture → (↥capture_1 → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr
                                                                             (Window.render capture_1 g) (Equiv.refl Bool))) (DFunLike.coe (F := (Fin capture → (↥capture_1 → Bool) × Bool) ≃ (Fin capture → (↥capture_1 → Bool) × Bool))
                                                                             (β := fun (x : Fin capture → (↥capture_1 → Bool) × Bool) => Fin capture → (↥capture_1 → Bool) × Bool) (Equiv.arrowCongr (Equiv.refl (Fin capture))
                                                                             (Equiv.prodCongr i.2 (Equiv.refl Bool))) (z i.1) : Fin capture → (↥capture_1 → Bool) × Bool) : Fin capture → (↥capture_1 → Bool) × Bool) from (by
                                                                              set_option backward.isDefEq.respectTransparency false in
                                                                              let q6 := GermKit.U.standard Type
                                                                              let q10 := Packet Keys
                                                                              let q26 := Lane Keys lanes
                                                                              let q32 := HPerm q10
                                                                              let q33 := HEquiv.eval (ieval move (std g)) i
                                                                              let q34 := isnd q33
                                                                              let q35 := ifst q33
                                                                              let q36 := ieval z q35
                                                                              have q52 := @HEquiv.eval._proof_1 Slots Slots (ieval move (std g)) i
                                                                              have q59 := @ieval._proof_1 (fixed Gate) (HPerm Slots) move (std g)
                                                                              let q73 := HEquiv q26 q26
                                                                              have q82 := @HEquiv.eval._proof_1 q26 q26 (relay (compress g)) (pickLane z i)
                                                                              have q87 := @HEquiv.eval._proof_1 q26 q26 (relay (isnd i)) (ieval z (ifst i))
                                                                              have q108 := fun (q1 : ShelfModel.Stage) => have q106 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 690000000) q2) => have q104 := (fun
                                                                                (q4 : ShelfModel.Sample → Window) (q5 : Rep q1 payload q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q4
                                                                                (@Transfer.Prog.models_empty q1) q5 :); have q8 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q4 i⟩) q7 :);
                                                                                have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q4 i)) (@Transfer.Prog.models_empty q1) q8 :);
                                                                                have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q10 _ (fun i => ↥(q4 i) → Bool) (@Transfer.Prog.models_empty q1)
                                                                                (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ q9 (@Transfer.tr_std q1 Type Bool))) :);
                                                                                have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q10 _ (fun i => ↥(q4 i) → Bool) q11 (@Transfer.Prog.rep_readType q1 _ _ _ _
                                                                                (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ q9 (@Transfer.tr_std q1 Type Bool))) :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 ≃ ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q4 i) → Bool) ≃ (↥(q4 i) → Bool)) q9 q13 :);
                                                                                have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q103 := (fun (q16 : Reidx q1) (q17 : (i : ShelfModel.Sample) → ↥(q4
                                                                                (q16.run i)) × ((↥(q4 (q16.run i)) → Bool) ≃ (↥(q4 (q16.run i)) → Bool))) (q18 : Rep q16.stage i q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ Keys _ (fun i => ↥(q4 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                                                (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q1 _ _ _ q4 q5 q16))) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                                                (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q16.stage) (@Rep.reidx q1 _ _ _ q2 q3 q16))) :);
                                                                                have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q10 _ (fun i => ↥(q4 (q16.run i)) → Bool) (@Transfer.Prog.models_empty q16.stage)
                                                                                (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q19 (@Transfer.tr_std _ Type Bool))) :);
                                                                                have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q21 (@Transfer.tr_std q16.stage Type Bool) :);
                                                                                have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj q10 Bit) _
                                                                                (fun i => (↥(q4 (q16.run i)) → Bool) × Bool) q20 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q24 :);
                                                                                have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => Fin (q2 (q16.run i)) → (↥(q4 (q16.run i)) → Bool) × Bool) q19 q25 :);
                                                                                have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q102 := (fun (q29 : Reidx q16.stage) (q30 : (i : ShelfModel.Sample) → ↥(q4
                                                                                (q16.run (q29.run i))) → Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool) (q31 : Rep q29.stage z q30) =>
                                                                                have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q2 (q16.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx
                                                                                (Rep.reidx q3 q16) q29) :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 (q16.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q38 :); have q40 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Window) (fixed Window) _ payload _ (fun i => q4 (q16.run (q29.run i))) (@Transfer.Prog.models_empty q29.stage) (Rep.reidx (Rep.reidx q5 q16) q29) :);
                                                                                have q41 := (@Transfer.Prog.rep_readType q29.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                                                                                (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q4 (q16.run (q29.run i))⟩) q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ Keys _ (fun i => ↥(q4 (q16.run (q29.run i)))) (@Transfer.Prog.models_empty q29.stage) q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ Bit _ (fun i => Bool) q42 (@Transfer.tr_std q29.stage Type Bool) :); have q44 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q43 :);
                                                                                have q45 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q10 _ (fun i => ↥(q4 (q16.run (q29.run i))) → Bool)
                                                                                (@Transfer.Prog.models_empty q29.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q45
                                                                                (@Transfer.tr_std q29.stage Type Bool) :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q46 :); have q48 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) q6 _ (ProdObj q10 Bit) _ (fun i => (↥(q4 (q16.run (q29.run i))) → Bool) × Bool) q39 q47 :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                                                ρ.1.2 → ρ.2) _ _ q48 :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool) × Bool) (@Transfer.Prog.models_empty q29.stage) q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => Fin
                                                                                (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool) q50 q49 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q10 _
                                                                                (fun i => ↥(q4 (q16.run (q29.run i))) → Bool) q45 q44 :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q53 :);
                                                                                have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool)) q42 q54 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _
                                                                                (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool)))
                                                                                (@Transfer.Prog.models_empty q29.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Slots _ (fun i => ↥(q4 (q16.run
                                                                                (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool))) q57 q56 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                Type) q6 _ (fixed Gate) _ (fun i => Gate) (@Transfer.Prog.models_empty q29.stage) (@Transfer.tr_std q29.stage Type Gate) :);
                                                                                have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HPerm Slots) _ (fun i => ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run
                                                                                (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool)) ≃ ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool))) q60 (@Transfer.Prog.rep_readType _ _ _ _ _ q58) :); have q62 := (Transfer.Prog.rep_read _ _ _ _ _ move._proof_1 _ q40 :);
                                                                                have q63 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (fixed Gate) (HPerm Slots))
                                                                                (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty (fixed Gate))
                                                                                (HPerm Slots)) move (fun i => ⟨⟨PUnit.unit, Gate⟩, ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool)) ≃ ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool))⟩) (fun i g =>
                                                                                Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft (Window.render (q4 (q16.run (q29.run i))) g))) q61 q62 :);
                                                                                have q64 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) (fixed Gate) _ (std g) _ (fun i => g) q63 (@Transfer.tr_std q29.stage Gate g) :);
                                                                                have q65 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv Slots Slots) (Transfer.Prog.push
                                                                                ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Slots) Slots) (ieval move (std g)) (fun i =>
                                                                                ⟨⟨PUnit.unit, ↥(q4 (q16.run (q29.run i))) × ((↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool))⟩, ↥(q4 (q16.run (q29.run i))) × ((↥(q4
                                                                                (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool))⟩) (fun i => Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft
                                                                                (Window.render (q4 (q16.run (q29.run i))) g))) q58 (Transfer.Prog.rep_read _ _ _ _ _ q59 _ q64) :); have q66 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                                ρ.1.1.2) Slots _ i _ (fun i => q17 (q29.run i)) q65 (@Rep.reidx _ _ _ i q17 q18 q29) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q32 _
                                                                                (fun i => (↥(q4 (q16.run (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool)) q42 q54 :); have q68 := (@Transfer.Prog.models_push q29.stage
                                                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (ProdObj Keys q32) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) q32) q33 (fun i => ⟨⟨PUnit.unit, ↥(q4 (q16.run (q29.run i)))⟩, (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool) ≃ (↥(q4 (q16.run (q29.run i))) → Bool)⟩) (fun i => DFunLike.coe (Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft
                                                                                (Window.render (q4 (q16.run (q29.run i))) g))) (q17 (q29.run i))) q67 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q66) :);
                                                                                have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Keys q32 q33) _ q68 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _
                                                                                (fun i => ↥(q4 (q16.run (q29.run i)))) q37 q41 :); have q71 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ =>
                                                                                (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                (fixed ℕ) Transfer.Prog.empty lanes) Keys) q34 (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q29.run i))⟩, ↥(q4 (q16.run (q29.run i)))⟩) (fun i => (DFunLike.coe
                                                                                (Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft (Window.render (q4 (q16.run (q29.run i))) g))) (q17 (q29.run i))).2) q70 q69 :);
                                                                                have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes q34) _ q71 :); have q74 := (@Transfer.Prog.models_push q29.stage
                                                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26) (relay q34) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run (q29.run i))) → (↥(q4
                                                                                (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl
                                                                                (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (DFunLike.coe (Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft (Window.render (q4
                                                                                (q16.run (q29.run i))) g))) (q17 (q29.run i))).2 (Equiv.refl Bool))) q51 q72 :); have q75 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (@ifst._proof_1 Keys GroupOnly q33) _ (@Transfer.Prog.models_push _ _ _ _ _ q33 _ _ q55 (Transfer.Prog.rep_read _ _ _ _ _ q52 _ q66)) :);
                                                                                have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q26 _ (fun i => Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run
                                                                                (q29.run i))) → Bool) × Bool) q42 q49 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q26) _ z _ q30 q76 q31 :);
                                                                                have q78 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Keys (Transfer.Prog.push
                                                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q26) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) q26) z) q35 (fun i => ⟨⟨⟨PUnit.unit, ↥(q4 (q16.run (q29.run i)))⟩, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, q30 i⟩) (fun i => (DFunLike.coe (Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i))))
                                                                                (Equiv.mulLeft (Window.render (q4 (q16.run (q29.run i))) g))) (q17 (q29.run i))).1) q77 q75 :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (@ieval._proof_1 Keys q26 z q35) _ q78 :); have q80 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
                                                                                (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26) (relay q34)) q36 (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Equiv.arrowCongr
                                                                                (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (DFunLike.coe (Equiv.prodCongr (Equiv.refl ↥(q4 (q16.run (q29.run i)))) (Equiv.mulLeft
                                                                                (Window.render (q4 (q16.run (q29.run i))) g))) (q17 (q29.run i))).2 (Equiv.refl Bool))⟩) (fun i => q30 i (DFunLike.coe (Equiv.prodCongr (Equiv.refl ↥(q4
                                                                                (q16.run (q29.run i)))) (Equiv.mulLeft (Window.render (q4 (q16.run (q29.run i))) g))) (q17 (q29.run i))).1) q74 q79 :);
                                                                                have q81 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q26 q26 (relay q34) q36) _ q80 :); have q83 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                                (compress._proof_1 g) _ q40 :); have q84 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q32
                                                                                (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) (compress g)
                                                                                (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q29.run i))⟩, ↥(q4 (q16.run (q29.run i)))⟩) (fun i => Window.render (q4 (q16.run (q29.run i))) g) q70 q83 :);
                                                                                have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (compress g)) _ q84 :); have q86 := (@Transfer.Prog.models_push q29.stage
                                                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26) (relay (compress g)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩) (fun i =>
                                                                                Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (Window.render (q4 (q16.run (q29.run i))) g) (Equiv.refl Bool))) q51 q85 :);
                                                                                have q88 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Keys q32 i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q67
                                                                                (@Rep.reidx _ _ _ i q17 q18 q29)) :); have q89 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ =>
                                                                                (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q32 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                                                (fixed ℕ) Transfer.Prog.empty lanes) Keys) (isnd i) (fun i => ⟨⟨PUnit.unit, q2 (q16.run (q29.run i))⟩, ↥(q4 (q16.run (q29.run i)))⟩) (fun i => (q17
                                                                                (q29.run i)).2) q70 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (isnd i)) _ q89 :);
                                                                                have q91 := (@Transfer.Prog.models_push q29.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26) (relay (isnd i)) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩) (fun i =>
                                                                                Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (q17 (q29.run i)).2 (Equiv.refl Bool))) q51 q90 :);
                                                                                have q92 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Keys GroupOnly i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ _ q55
                                                                                (@Rep.reidx _ _ _ i q17 q18 q29)) :); have q93 := (@Transfer.Prog.models_push q29.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ =>
                                                                                ρ.1.1.2) Keys (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q26) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                                                                (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) q26) z) (ifst i) (fun i => ⟨⟨⟨PUnit.unit, ↥(q4 (q16.run
                                                                                (q29.run i)))⟩, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, q30 i⟩) (fun i => (q17 (q29.run i)).1) q77 q92 :);
                                                                                have q94 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys q26 z (ifst i)) _ q93 :); have q95 := (@Transfer.Prog.models_push q29.stage
                                                                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26)
                                                                                (relay (isnd i))) (ieval z (ifst i)) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (q17
                                                                                (q29.run i)).2 (Equiv.refl Bool))⟩) (fun i => q30 i (q17 (q29.run i)).1) q91 q94 :); have q96 := (@Transfer.Prog.models_push q29.stage
                                                                                ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q26 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                                                ρ.1.2 ≃ ρ.2) q73 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q26) q26)
                                                                                (relay (compress g))) (pickLane z i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q2 (q16.run (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Fin (q2 (q16.run
                                                                                (q29.run i))) → (↥(q4 (q16.run (q29.run i))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (Window.render (q4
                                                                                (q16.run (q29.run i))) g) (Equiv.refl Bool))⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q2 (q16.run (q29.run i))))) (Equiv.prodCongr (q17
                                                                                (q29.run i)).2 (Equiv.refl Bool))) (q30 i (q17 (q29.run i)).1)) q86 (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q95) :); have q97 := (Transfer.tr_eq _ _
                                                                                (pickLane z q33) (HEquiv.eval (relay (compress g)) (pickLane z i)) _ _ q81 (Transfer.Prog.rep_read _ _ _ _ _ q82 _ q96) :); have q100 := (fun
                                                                                (q98 : ShelfModel.Sample) => q0 (q2 (q16.run (q29.run q98))) (q4 (q16.run (q29.run q98))) (q17 (q29.run q98)) (q30 q98) :); (Transfer.doneBase q29.stage _
                                                                                (Transfer.finish _ _ q97 q100) :) :); (Transfer.discharge _ _ Samples _ _ q28 q102 :) :); (Transfer.discharge _ _ Slots _ _ q15 q103 :) :);
                                                                                (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q104 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q106 :)
                                                                              exact Transfer.doneClose _ _ q108); clear z i; intro capture capture i z); rfl

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

section RAvg

variable {I : NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I]
    {f : I → G.R}

lemma ravg_unit (lf : Legal f) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ravg f ∧ ravg f ≤ 1 :=
  ⟨(ravg_const 0).symm.le.trans (ravg_mono (by exact fun I_1 => plot_fun fun J r x a => legal_auto 0 J) lf (fun i => (b i).1)),
   (ravg_mono lf (h := fun _ => 1) (by exact fun I_1 => plot_fun fun J r x a => legal_auto 1 J) (fun i => (b i).2)).trans (ravg_const 1).le⟩

lemma ravg_div (x : G.R) (lf : Legal f) : ravg f / x = ravg fun i => f i / x := by
  simp only [div_eq_inv_mul, ravg_mul _ lf]

end RAvg

lemma relay_bijective (q : GroupOnly) : Function.Bijective (relay (n := lanes) q) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  (suffices qqq0 : ∀ (capture : ℕ) (capture_1 : Window) (q : (↥capture_1 → Bool) ≃ (↥capture_1 → Bool)), (∀ ⦃a₁ a₂ : Fin capture → (↥capture_1 → Bool) × Bool⦄, DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr q
     (Equiv.refl Bool))) a₁ = DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr q (Equiv.refl Bool))) a₂ → a₁ = a₂) ∧ ∀ (b : Fin capture → (↥capture_1 → Bool) × Bool), ∃ a, DFunLike.coe (Equiv.arrowCongr (Equiv.refl
     (Fin capture)) (Equiv.prodCongr q (Equiv.refl Bool))) a = b from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq7 := Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload
      let qq9 := GermKit.U.standard Type
      let qq13 := Packet Keys
      let qq29 := ProdObj qq13 Bit
      let qq33 := Lane Keys lanes
      let qq72 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) qq9 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq9 Transfer.Prog.empty qq33) qq33
      have qq135 := fun (qq1 : ShelfModel.Stage) => have qq133 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 (SlackN 690000000) qq2) => have qq131 := (fun (qq4 : ShelfModel.Sample → Window) (qq5 : Rep qq1 payload qq4) =>
        have qq6 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ qq4 (@Transfer.Prog.models_empty qq1) qq5 :); have qq8 := (@Transfer.Prog.rep_readType qq1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) qq7
        (fun i => ⟨PUnit.unit, qq4 i⟩) qq6 :); have qq10 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 i)) (@Transfer.Prog.models_empty qq1) qq8 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq9 _ Bit _ (fun i => Bool) qq10 (@Transfer.tr_std qq1 Type Bool) :); have qq12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq11 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _
        (fun i => ↥(qq4 i) → Bool) (@Transfer.Prog.models_empty qq1) qq12 :); have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 i) → Bool) qq14 qq12 :); have qq16 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq15 :); have qq130 := (fun (qq17 : Reidx qq1) (qq18 : (i : ShelfModel.Sample) → (↥(qq4 (qq17.run i)) → Bool) ≃ (↥(qq4 (qq17.run i)) → Bool)) (qq19 : Rep qq17.stage q qq18) =>
        have qq20 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _ (fun i => Fin (qq2 (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq17.stage) (@Rep.reidx qq1 _ _ _ qq2 qq3 qq17))) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => qq4 (qq17.run i))
        (@Transfer.Prog.models_empty qq17.stage) (Rep.reidx qq5 qq17) :); have qq22 := (@Transfer.Prog.rep_readType qq17.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) qq7 (fun i => ⟨PUnit.unit, qq4 (qq17.run i)⟩) qq21 :);
        have qq23 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq17.run i))) (@Transfer.Prog.models_empty qq17.stage) qq22 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i =>
        Bool) qq23 (@Transfer.tr_std qq17.stage Type Bool) :); have qq25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq24 :); have qq26 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4
        (qq17.run i)) → Bool) (@Transfer.Prog.models_empty qq17.stage) qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq26 (@Transfer.tr_std qq17.stage Type Bool) :);
        have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq27 :); have qq30 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq29 _ (fun i => (↥(qq4 (qq17.run i)) → Bool) × Bool) qq20 qq28 :);
        have qq31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq30 :); have qq81 := (fun (qq32 : Obj.El qq33) (qq34 : Reidx qq17.stage) (qq35 : (i : ShelfModel.Sample) → Fin (qq2 (qq17.run (qq34.run i))) → (↥(qq4 (qq17.run
        (qq34.run i))) → Bool) × Bool) (qq36 : Rep qq34.stage qq32 qq35) => have qq37 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq17.run (qq34.run i))) (@Transfer.Prog.models_empty qq34.stage)
        (Rep.reidx (Rep.reidx qq3 qq17) qq34) :); have qq38 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _ (fun i => Fin (qq2 (qq17.run
        (qq34.run i)))) (@Transfer.Prog.models_empty qq34.stage) qq38 :); have qq40 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq17.run (qq34.run i)))) (@Transfer.Prog.models_empty qq34.stage)
        (@Transfer.Prog.rep_readType _ _ _ qq7 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq34.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq5 qq17) qq34))) :); have qq41 := (Transfer.Prog.models_push _
        (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq40 (@Transfer.tr_std qq34.stage Type Bool) :); have qq42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq41 :); have qq43 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq17.run (qq34.run i))) → Bool) (@Transfer.Prog.models_empty qq34.stage) qq42 :); have qq44 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq43
        (@Transfer.tr_std qq34.stage Type Bool) :); have qq45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq44 :); have qq46 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq29 _ (fun i => (↥(qq4 (qq17.run
        (qq34.run i))) → Bool) × Bool) qq39 qq45 :); have qq47 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq46 :); have qq79 := (fun (qq48 : Obj.El qq33) (qq49 : Reidx qq34.stage) (qq50 : (i : ShelfModel.Sample) → Fin (qq2
        (qq17.run (qq34.run (qq49.run i)))) → (↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool) (qq51 : Rep qq49.stage qq48 qq50) => have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _ (fun i => Fin (qq2
        (qq17.run (qq34.run (qq49.run i))))) (@Transfer.Prog.models_empty qq49.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq49.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx qq3 qq17) qq34) qq49))) :); have qq53 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq17) qq34) qq49 :); have qq54 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _
        (fun i => qq4 (qq17.run (qq34.run (qq49.run i)))) (@Transfer.Prog.models_empty qq49.stage) qq53 :); have qq55 := (@Transfer.Prog.rep_readType qq49.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) qq7 (fun i => ⟨PUnit.unit, qq4
        (qq17.run (qq34.run (qq49.run i)))⟩) qq54 :); have qq56 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq17.run (qq34.run (qq49.run i))))) (@Transfer.Prog.models_empty qq49.stage) qq55 :);
        have qq57 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq56 (@Transfer.tr_std qq49.stage Type Bool) :); have qq58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq57 :);
        have qq59 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) (@Transfer.Prog.models_empty qq49.stage) qq58 :); have qq60 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq9 _ Bit _ (fun i => Bool) qq59 (@Transfer.tr_std qq49.stage Type Bool) :); have qq61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq60 :); have qq62 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq29 _
        (fun i => (↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool) qq52 qq61 :); have qq63 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq33 _
        (fun i => Fin (qq2 (qq17.run (qq34.run (qq49.run i)))) → (↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool) (@Transfer.Prog.models_empty qq49.stage) qq63 :); have qq65 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq9 _ qq33 _ (fun i => Fin (qq2 (qq17.run (qq34.run (qq49.run i)))) → (↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool) qq64 qq63 :); have qq66 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq17) qq34) qq49 :);
        have qq67 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq17.run (qq34.run (qq49.run i)))) (@Transfer.Prog.models_empty qq49.stage) qq66 :); have qq68 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq17.run (qq34.run (qq49.run i))))) qq67 qq55 :); have qq69 := (Rep.reidx (@Rep.reidx _ _ _ q qq18 qq19 qq34) qq49 :); have qq70 := (Transfer.Prog.models_push _ (fun ρ =>
        (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm qq13) _ q _ (fun i => qq18 (qq34.run (qq49.run i))) qq68 qq69 :); have qq71 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes q) _ qq70 :);
        have qq73 := (@Transfer.Prog.models_push qq49.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq33 qq33) qq72 (relay q) (fun i => ⟨⟨PUnit.unit, Fin (qq2 (qq17.run (qq34.run (qq49.run i)))) → (↥(qq4
        (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq17.run (qq34.run (qq49.run i)))) → (↥(qq4 (qq17.run (qq34.run (qq49.run i)))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run (qq34.run
        (qq49.run i)))))) (Equiv.prodCongr (qq18 (qq34.run (qq49.run i))) (Equiv.refl Bool))) qq65 qq71 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) qq33 _ qq32 _ (fun i => qq35 (qq49.run i)) qq73
        (@Rep.reidx _ qq33 _ qq32 qq35 qq36 qq49) :); have qq75 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq33 qq33 (relay q) qq32) _ qq74 :); have qq76 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq33 qq33
        (relay q) qq48) _ (@Transfer.Prog.models_push _ _ _ qq33 _ qq48 _ qq50 qq73 qq51) :); have qq77 := (Transfer.tr_eq _ _ (HEquiv.eval (relay q) qq32) (HEquiv.eval (relay q) qq48) _ _ qq75 qq76 :); (Transfer.tr_arrow _ _ _ _ qq77
        (@Transfer.tr_eq _ qq33 _ qq32 qq48 _ qq50 (@Rep.reidx _ qq33 _ qq32 qq35 qq36 qq49) qq51) :) :); (@Transfer.tr_all qq34.stage qq33 (fun i => Fin (qq2 (qq17.run (qq34.run i))) → (↥(qq4 (qq17.run (qq34.run i))) → Bool) × Bool)
        (fun ⦃a₂⦄ => HEquiv.eval (relay q) qq32 = HEquiv.eval (relay q) a₂ → qq32 = a₂) (fun i ⦃a₂⦄ => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run (qq34.run i))))) (Equiv.prodCongr (qq18 (qq34.run i)) (Equiv.refl Bool)))
        (qq35 i) = DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run (qq34.run i))))) (Equiv.prodCongr (qq18 (qq34.run i)) (Equiv.refl Bool))) a₂ → qq35 i = a₂) qq47 qq79 :) :); have qq82 := (Transfer.tr_all qq33 _ (fun ⦃a₁⦄ =>
        ∀ ⦃a₂ : Obj.El qq33⦄, HEquiv.eval (relay q) a₁ = HEquiv.eval (relay q) a₂ → a₁ = a₂) (fun i ⦃a₁⦄ => ∀ ⦃a₂ : Fin (qq2 (qq17.run i)) → (↥(qq4 (qq17.run i)) → Bool) × Bool⦄, DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2
        (qq17.run i)))) (Equiv.prodCongr (qq18 i) (Equiv.refl Bool))) a₁ = DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run i)))) (Equiv.prodCongr (qq18 i) (Equiv.refl Bool))) a₂ → a₁ = a₂) qq31 qq81 :); have qq124 := (fun
        (qq83 : Obj.El qq33) (qq84 : Reidx qq17.stage) (qq85 : (i : ShelfModel.Sample) → Fin (qq2 (qq17.run (qq84.run i))) → (↥(qq4 (qq17.run (qq84.run i))) → Bool) × Bool) (qq86 : Rep qq84.stage qq83 qq85) =>
        have qq87 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _ (fun i => Fin (qq2 (qq17.run (qq84.run i)))) (@Transfer.Prog.models_empty qq84.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq84.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx qq3 qq17) qq84))) :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i =>
        ↥(qq4 (qq17.run (qq84.run i)))) (@Transfer.Prog.models_empty qq84.stage) (@Transfer.Prog.rep_readType _ _ _ qq7 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty qq84.stage) (@Rep.reidx _ _ _ _ _
        (Rep.reidx qq5 qq17) qq84))) :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq88 (@Transfer.tr_std qq84.stage Type Bool) :); have qq90 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ qq89 :); have qq91 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq17.run (qq84.run i))) → Bool) (@Transfer.Prog.models_empty qq84.stage) qq90 :);
        have qq92 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq91 (@Transfer.tr_std qq84.stage Type Bool) :); have qq93 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq92 :);
        have qq94 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq29 _ (fun i => (↥(qq4 (qq17.run (qq84.run i))) → Bool) × Bool) qq87 qq93 :); have qq95 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq94 :);
        have qq122 := (fun (qq96 : Obj.El qq33) (qq97 : Reidx qq84.stage) (qq98 : (i : ShelfModel.Sample) → Fin (qq2 (qq17.run (qq84.run (qq97.run i)))) → (↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) × Bool)
        (qq99 : Rep qq97.stage qq96 qq98) => have qq100 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq17) qq84) qq97 :); have qq101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => qq2 (qq17.run (qq84.run
        (qq97.run i)))) (@Transfer.Prog.models_empty qq97.stage) qq100 :); have qq102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ qq101 :); have qq103 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ (HFin lanes) _
        (fun i => Fin (qq2 (qq17.run (qq84.run (qq97.run i))))) (@Transfer.Prog.models_empty qq97.stage) qq102 :); have qq104 := (Rep.reidx (Rep.reidx (Rep.reidx qq5 qq17) qq84) qq97 :); have qq105 := (Transfer.Prog.models_push _ (fun ρ =>
        Window) (fixed Window) _ payload _ (fun i => qq4 (qq17.run (qq84.run (qq97.run i)))) (@Transfer.Prog.models_empty qq97.stage) qq104 :); have qq106 := (@Transfer.Prog.rep_readType qq97.stage ((_ : PUnit.{1}) × Window) (fun ρ =>
        ↥ρ.2) qq7 (fun i => ⟨PUnit.unit, qq4 (qq17.run (qq84.run (qq97.run i)))⟩) qq105 :); have qq107 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Keys _ (fun i => ↥(qq4 (qq17.run (qq84.run (qq97.run i)))))
        (@Transfer.Prog.models_empty qq97.stage) qq106 :); have qq108 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq107 (@Transfer.tr_std qq97.stage Type Bool) :); have qq109 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 → ρ.2) _ _ qq108 :); have qq110 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq13 _ (fun i => ↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) (@Transfer.Prog.models_empty qq97.stage) qq109 :);
        have qq111 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ Bit _ (fun i => Bool) qq110 (@Transfer.tr_std qq97.stage Type Bool) :); have qq112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ qq111 :);
        have qq113 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq29 _ (fun i => (↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) × Bool) qq103 qq112 :); have qq114 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ qq113 :); have qq115 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq33 _ (fun i => Fin (qq2 (qq17.run (qq84.run (qq97.run i)))) → (↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) × Bool)
        (@Transfer.Prog.models_empty qq97.stage) qq114 :); have qq116 := (Transfer.Prog.models_push _ (fun ρ => Type) qq9 _ qq33 _ (fun i => Fin (qq2 (qq17.run (qq84.run (qq97.run i)))) → (↥(qq4 (qq17.run (qq84.run
        (qq97.run i)))) → Bool) × Bool) qq115 qq114 :); have qq117 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes q) _ (@Transfer.Prog.models_push _ _ _ _ _ q _ _ (@Transfer.Prog.models_push _ _ _ qq9 _ _ _ _ qq101 qq106)
        (@Rep.reidx _ _ _ q _ (@Rep.reidx _ _ _ q qq18 qq19 qq84) qq97)) :); have qq118 := (@Transfer.Prog.models_push qq97.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv qq33 qq33) qq72 (relay q) (fun i =>
        ⟨⟨PUnit.unit, Fin (qq2 (qq17.run (qq84.run (qq97.run i)))) → (↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) × Bool⟩, Fin (qq2 (qq17.run (qq84.run (qq97.run i)))) → (↥(qq4 (qq17.run (qq84.run (qq97.run i)))) → Bool) × Bool⟩)
        (fun i => Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run (qq84.run (qq97.run i)))))) (Equiv.prodCongr (qq18 (qq84.run (qq97.run i))) (Equiv.refl Bool))) qq116 qq117 :); have qq119 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) qq33 _ qq96 _ qq98 qq118 qq99 :); have qq120 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 qq33 qq33 (relay q) qq96) _ qq119 :); (Transfer.tr_eq _ _ (HEquiv.eval (relay q) qq96) _ _ _ qq120
        (@Rep.reidx _ qq33 _ qq83 qq85 qq86 qq97) :) :); (@Transfer.tr_ex qq84.stage qq33 (fun i => Fin (qq2 (qq17.run (qq84.run i))) → (↥(qq4 (qq17.run (qq84.run i))) → Bool) × Bool) (fun a => HEquiv.eval (relay q) a = qq83) (fun i a =>
        DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run (qq84.run i))))) (Equiv.prodCongr (qq18 (qq84.run i)) (Equiv.refl Bool))) a = qq85 i) qq95 qq122 :) :); have qq125 := (@Transfer.tr_all qq17.stage qq33 (fun i => Fin
        (qq2 (qq17.run i)) → (↥(qq4 (qq17.run i)) → Bool) × Bool) (fun b => ∃ a, HEquiv.eval (relay q) a = b) (fun i b => ∃ a, DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (qq2 (qq17.run i)))) (Equiv.prodCongr (qq18 i)
        (Equiv.refl Bool))) a = b) qq31 qq124 :); have qq128 := (fun (qq126 : ShelfModel.Sample) => qqq0 (qq2 (qq17.run qq126)) (qq4 (qq17.run qq126)) (qq18 qq126) :); have qq129 := (Transfer.finish _ _
        (Transfer.tr_and _ _ _ _ qq82 qq125) qq128 :); (Transfer.doneBase qq17.stage _ qq129 :) :); (Transfer.discharge _ _ GroupOnly _ _ qq16 qq130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type Window) qq131 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq133 :)
      exact Transfer.doneClose _ _ qq135); clear q; intro capture capture q); exact Equiv.bijective _

lemma ravg_relay {f : Path → G.R} (lf : Legal f) (q : GroupOnly) :
    (ravg fun l => f (relay q l)) = ravg f :=
  ravg_reindex _ (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay q)) J) ‹Plot x›))
    (relay_bijective q) lf

lemma ravg_symmetrize {f : Path → G.R} (lf : Legal f) :
    (ravg fun l => ravg fun q => f (relay q l)) = ravg f := by
  have e : (ravg fun l => ravg fun q => f (relay q l)) =
      ravg (fun q => ravg fun l => f (relay q l)) := reval_comm _ _ (by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (lf J_1) (Transfer.Prog.plot_read
        ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2)
        (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
        (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J_1) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ =>
        (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.plot_push
        ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
        (fixed ℕ) Transfer.Prog.empty lanes) Keys) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))
  simp_rw [e,ravg_relay lf,ravg_const]

set_option backward.isDefEq.respectTransparency false in
lemma sample_pick (f : (ℕ → ℕ) → Path → G.R) (lf : ∀ k, Legal (f k))
    (b : ∀ k i, 0 ≤ f k i ∧ f k i ≤ 1) :
    ∃ z : Samples, ∀ k,
      sts (ravg fun i => f k (pickLane z i)) = sts (ravg (f k)) := by
  obtain ⟨z,h⟩ := sample_stats (fun k l => ravg fun q => f k (relay q l))
    (by intro k; have := lf k; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J) (legal_auto (HPerm (Packet Keys)) J)) (plot_proof fun i => instTestableGroupOnly)) (plot_proof fun i =>
          instHFiniteHEquiv)) (plot_proof fun i => instNonemptyElGroupOnly)) (plot_fun fun J_1 r x_1 a => Plot.app (lf k J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ =>
      ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J_1)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl
      (Fin ρ.1.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
      (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) J_1) ‹Plot x_1›))) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))))))
    (fun k l => ravg_unit (by have := lf k; exact fun I => plot_fun fun J r x a => Plot.app (lf k J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
       ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push
       ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J) (Transfer.Prog.plot_read
       ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2))
       (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type)
       (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) J) ‹Plot x›))) (legal_auto l J)))) (fun q => b k _))
  refine ⟨z, fun k => ?_⟩
  have lk := lf k
  rw [ravg_prod (by exact fun I => plot_fun fun J r x a => Plot.app (lk J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J) (Transfer.Prog.plot_read
    ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ => (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2)) (Equiv.prodCongr ρ.2
    (Equiv.refl Bool))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push
    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HPerm (Packet Keys))) J) ‹Plot x›))))) (Plot.app (legal_ieval_const z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2)
    (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) GroupOnly) J) ‹Plot x›))))))]
  simpa only [pickLane_pair,ravg_symmetrize lk] using h k

abbrev Probe := Gate × Vec × ℝ
abbrev Book (V : C.Obj) := Cert V precision certRadius lanes fullMenu

open Cardinal in
private lemma code : ∃ p : (ℕ → ℕ) → Probe × Probe, Function.Surjective p := by
  have prod {A B : Type} (a : #A ≤ 𝔠) (b : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
    simpa [mk_prod] using mul_le_mul' a b
  have v : #Vec ≤ 𝔠 := calc
    _ ≤ #(ℕ → ℝ) := mk_le_of_injective DFunLike.coe_injective
    _ = _ := by simp [mk_real]
  have r : #Probe ≤ 𝔠 := prod (mk_le_aleph0.trans aleph0_lt_continuum.le)
    (prod v mk_real.le)
  obtain ⟨e⟩ : #(Probe × Probe) ≤ #(ℕ → ℕ) :=
    (prod r r).trans (by simp)
  exact ⟨_, (Function.leftInverse_invFun e.injective).surjective⟩

variable (c : Book V)

def rectangle (p : Probe) (l : Path) : V.Sub :=
  (c.flag (vector p.2.1) (relay (compress p.1) l)).cut (std p.2.2)

lemma legal_rectangle (p) : Legal (rectangle c p) := by unfold rectangle; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_cut J) (legal_auto V J)) (Plot.app (Plot.app (c.legal J) (legal_auto
                                                          (vector p.2.1) J)) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2)
                                                          (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                          (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Lane Keys lanes) (Lane Keys lanes)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                          (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) (relay (compress p.1))) J) ‹Plot x›)))) (legal_auto
  (std p.2.2) J)

def intersection (p q : Probe) (l : Path) : G.R :=
  (rectangle c p l ⊓ rectangle c q l).dim / V.dim

lemma legal_intersection (p q) : Legal (intersection c p q) := by
  unfold intersection; exact fun I => plot_fun fun J r x a => Plot.app (Scale.legal_div_const (HX.Obj.dim V) J) (Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J)
    (legal_auto V J)) (Plot.app (legal_rectangle c p J) ‹Plot x›)) (Plot.app (legal_rectangle c q J) ‹Plot x›)))

lemma intersection_unit (pos : 0 < V.dim) (p q) (l) :
    0 ≤ intersection c p q l ∧ intersection c p q l ≤ 1 :=
  ⟨div_nonneg (HX.Obj.Sub.dim_nonneg _) pos.le, (div_le_one pos).mpr (HX.Obj.Sub.dim_le _)⟩

lemma compress_one : compress 1 = 1 := by (suffices q0 : ∀ (capture : Window), @Eq ((↥capture → Bool) ≃ (↥capture → Bool)) (Window.render capture 1) (Equiv.refl (↥capture → Bool)) from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Window)
                                                (fixed Window) _ payload _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (compress._proof_1 1) _ q4 :); have q6 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) (GermKit.U.standard Type) _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q4) :); have q7 := (Transfer.Prog.models_push _
                                                (fun ρ => Type) (GermKit.U.standard Type) _ Bit _ (fun i => Bool) q6 (@Transfer.tr_std q1 Type Bool) :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q7 :);
                                                have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet Keys) _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) q8 :);
                                                have q10 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 (Packet Keys)) _ q9 :); have q12 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (compress 1) _ _ _ q5 q10) (fun
                                                (q11 : ShelfModel.Sample) => q0 (q2 q11)) :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q13 :)
                                              exact Transfer.doneClose _ _ q15); intro capture); exact Window.render_one _

lemma relay_one (l : Path) : relay (compress 1) l = l := by
  rw [compress_one]; (suffices q0 : ∀ (capture : ℕ) (capture_1 : Window) (l : Fin capture → (↥capture_1 → Bool) × Bool), DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture)) (Equiv.prodCongr (Equiv.refl (↥capture_1 → Bool))
                        (Equiv.refl Bool))) l = l from (by
                         set_option backward.isDefEq.respectTransparency false in
                         let q6 := GermKit.U.standard Type
                         let q15 := Packet Keys
                         let q24 := Lane Keys lanes
                         have q54 := fun (q1 : ShelfModel.Stage) => have q52 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 (SlackN 690000000) q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q2
                           (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 i))
                           (@Transfer.Prog.models_empty q1) q8 :); have q50 := (fun (q4 : ShelfModel.Sample → Window) (q5 : Rep q1 payload q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q4
                           (@Transfer.Prog.models_empty q1) q5 :); have q11 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window)
                           (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q4 i⟩) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q4 i)) (@Transfer.Prog.models_empty q1) q11 :);
                           have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q12 (@Transfer.tr_std q1 Type Bool) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :);
                           have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => ↥(q4 i) → Bool) (@Transfer.Prog.models_empty q1) q14 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i =>
                           Bool) q16 (@Transfer.tr_std q1 Type Bool) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj q15 Bit) _
                           (fun i => (↥(q4 i) → Bool) × Bool) q9 q18 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q49 := (fun (q21 : Reidx q1) (q22 : (i : ShelfModel.Sample) → Fin (q2
                           (q21.run i)) → (↥(q4 (q21.run i)) → Bool) × Bool) (q23 : Rep q21.stage l q22) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q2 (q21.run i)))
                           (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ _ q2 q3 q21))) :);
                           have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q4 (q21.run i))) (@Transfer.Prog.models_empty q21.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ _ q4 q5 q21))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q26
                           (@Transfer.tr_std q21.stage Type Bool) :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q15 _ (fun i => ↥(q4
                           (q21.run i)) → Bool) (@Transfer.Prog.models_empty q21.stage) q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q29 (@Transfer.tr_std q21.stage Type Bool) :);
                           have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (ProdObj q15 Bit) _ (fun i => (↥(q4
                           (q21.run i)) → Bool) × Bool) q25 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Fin (q2
                           (q21.run i)) → (↥(q4 (q21.run i)) → Bool) × Bool) (@Transfer.Prog.models_empty q21.stage) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q24 _ (fun i => Fin (q2 (q21.run i)) → (↥(q4
                           (q21.run i)) → Bool) × Bool) q34 q33 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q2 (q21.run i)) (@Transfer.Prog.models_empty q21.stage) (Rep.reidx q3 q21) :);
                           have q37 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q4 (q21.run i))) q36 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                           (@Transfer.Prog.models_empty q21.stage) (@Rep.reidx q1 _ _ _ q4 q5 q21))) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q15) _ q29 :); have q39 := (Transfer.Prog.models_push _
                           (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (HPerm q15) _ 1 _ (fun i => Equiv.refl (↥(q4 (q21.run i)) → Bool)) q37 q38 :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes 1) _ q39 :);
                           have q41 := (@Transfer.Prog.models_push q21.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q24 q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                           (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q24) q24) (relay 1) (fun i => ⟨⟨PUnit.unit, Fin (q2 (q21.run i)) → (↥(q4 (q21.run i)) → Bool) × Bool⟩, Fin (q2 (q21.run i)) → (↥(q4
                           (q21.run i)) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q2 (q21.run i)))) (Equiv.prodCongr (Equiv.refl (↥(q4 (q21.run i)) → Bool)) (Equiv.refl Bool))) q35 q40 :);
                           have q42 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q24 _ l _ q22 q41 q23 :); have q43 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q24 q24 (relay 1) l) _ q42 :);
                           have q44 := (Transfer.tr_eq _ _ (HEquiv.eval (relay 1) l) _ _ _ q43 q23 :); have q47 := (fun (q45 : ShelfModel.Sample) => q0 (q2 (q21.run q45)) (q4 (q21.run q45)) (q22 q45) :); (Transfer.doneBase q21.stage _
                           (Transfer.finish _ _ q44 q47) :) :); (Transfer.discharge _ _ Path _ _ q20 q49 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q50 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q52 :)
                         exact Transfer.doneClose _ _ q54); clear l; intro capture capture l); rfl

variable {L : Type*} [RankLat L]

/-- Rectangular-panel interface for constructing the meter. -/
structure Panels (action : GateAction L) (cheap : CompleteSublattice L) where
  panel : Probe → L
  dim_pos : 0 < V.dim
  value (p q) : len (panel p ⊓ panel q) = total L * sts (ravg (intersection c p q))
  rotate (g : Gate) (a t) : action g (panel (g,a,t)) = panel (1,a,t)
  mem (p) : panel p ∈ cheap

abbrev Sensor := Slots ⟶ᵢ (Temp Keys ×ᵢ (Path ×ᵢ fixed ℝ))

def sensor (z : Samples) (p : Probe) : Sensor :=
  opack (fun i => ipair (vector p.2.1)
    (ipair (relay (compress p.1) (pickLane z i)) (std p.2.2)))

set_option maxHeartbeats 4000000 in
lemma sensor_apply (z : Samples) (p : Probe) (i : Slots) :
    sensor z p i = ipair (vector p.2.1)
      (ipair (relay (compress p.1) (pickLane z i)) (std p.2.2)) := by
  unfold sensor; (suffices q0 : ∀ (capture : Window) (capture_1 : ℕ) (z : ↥capture → Fin capture_1 → (↥capture → Bool) × Bool) (i : ↥capture × ((↥capture → Bool) ≃ (↥capture → Bool))), (fun i => (Window.readout capture p.2.1, DFunLike.coe
                    (Equiv.arrowCongr (Equiv.refl (Fin capture_1)) (Equiv.prodCongr (Window.render capture p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture_1)) (Equiv.prodCongr i.2 (Equiv.refl Bool)))
                    (z i.1)), p.2.2)) i = (Window.readout capture p.2.1, DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin capture_1)) (Equiv.prodCongr (Window.render capture p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr
                    (Equiv.refl (Fin capture_1)) (Equiv.prodCongr i.2 (Equiv.refl Bool))) (z i.1)), p.2.2) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     let q6 := GermKit.U.standard Type
                     let q13 := Packet Keys
                     let q17 := ProdObj q13 Bit
                     let q20 := Lane Keys lanes
                     let q35 := Temp Keys
                     let q36 := fixed ℝ
                     let q37 := ProdObj Path q36
                     let q38 := ProdObj q35 q37
                     let q39 := vector p.2.1
                     let q40 : (Obj.El (HPerm q20)) := relay (compress p.1)
                     let q41 := std p.2.2
                     let q42 := opack fun i => ipair q39 (ipair (HEquiv.eval q40 (pickLane z i)) q41)
                     let q89 := HPerm q13
                     let q94 := HEquiv q20 q20
                     let q124 := ProdObj q20 q36
                     let q125 := HEquiv.eval q40 (pickLane z i)
                     let q126 := ipair q125 q41
                     have q136 := @HEquiv.eval._proof_1 q20 q20 (relay (isnd i)) (ieval z (ifst i))
                     have q166 := fun (q1 : ShelfModel.Stage) => have q164 := (fun (q2 : ShelfModel.Sample → Window) (q3 : Rep q1 payload q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ q2
                       (@Transfer.Prog.models_empty q1) q3 :); have q8 := (@Transfer.Prog.rep_readType q1 ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2) (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload)
                       (fun i => ⟨PUnit.unit, q2 i⟩) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 i)) (@Transfer.Prog.models_empty q1) q8 :); have q14 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q6 _ q13 _ (fun i => ↥(q2 i) → Bool) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ q6 _ _ _ _ q9 (@Transfer.tr_std q1 Type Bool))) :);
                       have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q14 (@Transfer.tr_std q1 Type Bool) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :);
                       have q162 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 (SlackN 690000000) q4) => have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ q4 (@Transfer.Prog.models_empty q1) q5 :);
                       have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q4 i)) (@Transfer.Prog.models_empty q1) q11 :);
                       have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => (↥(q2 i) → Bool) × Bool) q12 q16 :); have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q18 :);
                       have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 i) → (↥(q2 i) → Bool) × Bool) q9 q19 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q21 :);
                       have q161 := (fun (q23 : Reidx q1) (q24 : (i : ShelfModel.Sample) → ↥(q2 (q23.run i)) → Fin (q4 (q23.run i)) → (↥(q2 (q23.run i)) → Bool) × Bool) (q25 : Rep q23.stage z q24) => have q26 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
                       (@Transfer.Prog.models_empty q23.stage) (@Rep.reidx q1 _ _ _ q2 q3 q23))) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 (q23.run i)) → Bool)
                       (@Transfer.Prog.models_empty q23.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q26 (@Transfer.tr_std _ Type Bool))) :); have q28 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q6 _ q13 _ (fun i => ↥(q2 (q23.run i)) → Bool) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q26 (@Transfer.tr_std _ Type Bool))) :);
                       have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q2 (q23.run i)) → Bool) ≃ (↥(q2
                       (q23.run i)) → Bool)) q26 q29 :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q30 :); have q160 := (fun (q32 : Reidx q23.stage) (q33 : (i : ShelfModel.Sample) → ↥(q2 (q23.run
                       (q32.run i))) × ((↥(q2 (q23.run (q32.run i))) → Bool) ≃ (↥(q2 (q23.run (q32.run i))) → Bool))) (q34 : Rep q32.stage i q33) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _
                       (fun i => q2 (q23.run (q32.run i))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q3 q23) q32) :); have q44 := (@Transfer.Prog.rep_readType q32.stage ((_ : PUnit.{1}) × Window) (fun ρ => ↥ρ.2)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Window) (fixed Window) Transfer.Prog.empty payload) (fun i => ⟨PUnit.unit, q2 (q23.run (q32.run i))⟩) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q6 _ Keys _ (fun i => ↥(q2 (q23.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 (q23.run
                       (q32.run i))) → Bool) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q45 (@Transfer.tr_std _ Type Bool))) :);
                       have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2 (q23.run (q32.run i))) → Bool) q46 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q45
                       (@Transfer.tr_std _ Type Bool))) :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ GroupOnly _ (fun i => (↥(q2 (q23.run
                       (q32.run i))) → Bool) ≃ (↥(q2 (q23.run (q32.run i))) → Bool)) q45 q48 :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q6 _ Slots _ (fun i => ↥(q2 (q23.run (q32.run i))) × ((↥(q2 (q23.run (q32.run i))) → Bool) ≃ (↥(q2 (q23.run (q32.run i))) → Bool))) (@Transfer.Prog.models_empty q32.stage) q50 :);
                       have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => ↥(q2 (q23.run (q32.run i))) → ℝ) (@Transfer.Prog.models_empty q32.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                       (@Transfer.Prog.models_push _ _ _ q6 _ q36 _ _ q45 (@Transfer.tr_std _ Type ℝ))) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q23.run (q32.run i)))
                       (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx q5 q23) q32) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _
                       (HFin lanes) _ (fun i => Fin (q4 (q23.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => (↥(q2 (q23.run
                       (q32.run i))) → Bool) × Bool) q55 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q46 (@Transfer.tr_std _ Type Bool))) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Path _ (fun i => Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool)
                       (@Transfer.Prog.models_empty q32.stage) q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i => ℝ) q58 (@Transfer.tr_std q32.stage Type ℝ) :); have q60 := (Transfer.Prog.rep_readType _
                       (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) × ℝ) q52 q60 :);
                       have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q38 _ (fun i => (↥(q2 (q23.run (q32.run i))) → ℝ) × (Fin (q4 (q23.run
                       (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) × ℝ) q51 q62 :); have q119 := (fun (q64 : Obj.El Slots) (q65 : Reidx q32.stage) (q66 : (i : ShelfModel.Sample) → ↥(q2 (q23.run (q32.run
                       (q65.run i)))) × ((↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) ≃ (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool))) (q67 : Rep q65.stage q64 q66) => let q68 := (HEquiv.eval q40 (pickLane z q64) :);
                       let q69 := (ipair q68 q41 :); have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 (q23.run (q32.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage)
                       (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q23) q32) q65))) :);
                       have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i => ℝ) q70 (@Transfer.tr_std q65.stage Type ℝ) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :);
                       have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q35 _ (fun i => ↥(q2 (q23.run (q32.run (q65.run i)))) → ℝ) (@Transfer.Prog.models_empty q65.stage) q72 :); have q74 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q6 _ (HFin lanes) _ (fun i => Fin (q4 (q23.run (q32.run (q65.run i))))) (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                       (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q65.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q5 q23) q32) q65))) :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q13 _ (fun i => ↥(q2
                       (q23.run (q32.run (q65.run i)))) → Bool) (@Transfer.Prog.models_empty q65.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q70 (@Transfer.tr_std _ Type Bool))) :);
                       have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Bit _ (fun i => Bool) q75 (@Transfer.tr_std q65.stage Type Bool) :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q76 :);
                       have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i => (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool) q74 q77 :); have q79 := (Transfer.Prog.rep_readType _ (fun ρ =>
                       ρ.1.2 → ρ.2) _ _ q78 :); have q80 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Path _ (fun i => Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool)
                       (@Transfer.Prog.models_empty q65.stage) q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i => ℝ) q80 (@Transfer.tr_std q65.stage Type ℝ) :); have q82 := (Transfer.Prog.rep_readType _
                       (fun ρ => ρ.1.2 × ρ.2) _ _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q37 _ (fun i => (Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run
                       (q65.run i)))) → Bool) × Bool) × ℝ) q73 q82 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Window) (fixed Window) _ payload _ (fun i => q2 (q23.run (q32.run (q65.run i))))
                       (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q23) q32) q65) :); have q85 := (Transfer.Prog.rep_read _ _ _ _ _ (vector._proof_1 p.2.1) _ q84 :);
                       have q86 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q6 Transfer.Prog.empty q35) q37) q39 (fun i => ⟨⟨PUnit.unit, ↥(q2 (q23.run (q32.run (q65.run i)))) → ℝ⟩, (Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool) × ℝ⟩)
                       (fun i => Window.readout (q2 (q23.run (q32.run (q65.run i)))) p.2.1) q83 q85 :); have q87 := (@HEquiv.eval._proof_1 q20 q20 q40 (pickLane z q64) :); have q88 := (Transfer.Prog.rep_read _ _ _ _ _
                       (compress._proof_1 p.1) _ q84 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ lanes _ (fun i => q4 (q23.run (q32.run (q65.run i)))) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx (Rep.reidx
                       (Rep.reidx q5 q23) q32) q65) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 (q23.run (q32.run (q65.run i))))) q90 (@Transfer.Prog.rep_readType _ _ _ _ _ q84) :);
                       have q92 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q89 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6
                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) (compress p.1) (fun i => ⟨⟨PUnit.unit, q4 (q23.run (q32.run (q65.run i)))⟩, ↥(q2 (q23.run (q32.run (q65.run i))))⟩) (fun i =>
                       Window.render (q2 (q23.run (q32.run (q65.run i)))) p.1) q91 q88 :); have q93 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (compress p.1)) _ q92 :); have q95 := (Transfer.Prog.models_push _
                       (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool) (@Transfer.Prog.models_empty q65.stage) q79 :);
                       have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool) q95 q79 :);
                       have q97 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) q40 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, Fin (q4
                       (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (Window.render (q2
                       (q23.run (q32.run (q65.run i)))) p.1) (Equiv.refl Bool))) q96 q93 :); have q98 := (@HEquiv.eval._proof_1 q20 q20 (relay (isnd q64)) (ieval z (ifst q64)) :); have q99 := (Transfer.Prog.models_push _ (fun ρ =>
                       Type) q6 _ q13 _ (fun i => ↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) q75 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q70 (@Transfer.tr_std q65.stage Type Bool))) :);
                       have q100 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q89 _ (fun i => (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) ≃ (↥(q2
                       (q23.run (q32.run (q65.run i)))) → Bool)) q70 q100 :); have q102 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2) (ProdObj Keys q89) _ q64 _ q66 q101 q67 :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@isnd._proof_1 Keys q89 q64) _ q102 :); have q104 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q89 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                       (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) (isnd q64) (fun i => ⟨⟨PUnit.unit, q4 (q23.run (q32.run (q65.run i)))⟩, ↥(q2 (q23.run (q32.run (q65.run i))))⟩)
                       (fun i => (q66 i).2) q91 q103 :); have q105 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (isnd q64)) _ q104 :); have q106 := (@Transfer.Prog.models_push q65.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) (relay
                       (isnd q64)) (fun i => ⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run
                       (q65.run i)))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (q66 i).2 (Equiv.refl Bool))) q96 q105 :);
                       have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Keys GroupOnly q64) _ (@Transfer.Prog.models_push _ _ _ _ _ q64 _ q66 (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q70 q100) q67) :);
                       have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool) q70 q79 :);
                       have q109 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q20) _ z _ (fun i => q24 (q32.run (q65.run i))) q108 (Rep.reidx (@Rep.reidx _ _ _ z q24 q25 q32) q65) :);
                       have q110 := (@Transfer.Prog.models_push q65.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) Keys (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2)
                       (Arr Keys q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) q20) z) (ifst q64) (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q23.run
                       (q32.run (q65.run i))))⟩, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, q24 (q32.run (q65.run i))⟩) (fun i => (q66 i).1) q109 q107 :);
                       have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys q20 z (ifst q64)) _ q110 :); have q112 := (@Transfer.Prog.models_push q65.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
                       (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q6 Transfer.Prog.empty q20) q20) (relay (isnd q64))) (ieval z (ifst q64)) (fun i => ⟨⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, Fin (q4
                       (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (q66 i).2 (Equiv.refl Bool))⟩)
                       (fun i => q24 (q32.run (q65.run i)) (q66 i).1) q106 q111 :); have q113 := (@Transfer.Prog.models_push q65.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) q40)
                       (pickLane z q64) (fun i => ⟨⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run (q65.run i)))) → Bool) × Bool⟩, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run
                       (q65.run i)))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run (q65.run i)))) p.1) (Equiv.refl Bool))⟩) (fun i =>
                       DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (q66 i).2 (Equiv.refl Bool))) (q24 (q32.run (q65.run i)) (q66 i).1)) q97
                       (Transfer.Prog.rep_read _ _ _ _ _ q98 _ q112) :); have q114 := (@Transfer.Prog.models_push q65.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Path (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                       Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Path) q36) q68 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run
                       (q65.run i)))) → Bool) × Bool⟩, ℝ⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run (q65.run i)))) p.1)
                       (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (q66 i).2 (Equiv.refl Bool))) (q24 (q32.run (q65.run i)) (q66 i).1))) q81
                       (Transfer.Prog.rep_read _ _ _ _ _ q87 _ q113) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q36 _ q41 _ (fun i => p.2.2) q114 (@Transfer.tr_std q65.stage ℝ p.2.2) :);
                       have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Path q36 q68 q41) _ q115 :); have q117 := (@Transfer.Prog.models_push q65.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q37
                       (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                       Type) q6 Transfer.Prog.empty q35) q37) q39) q69 (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q23.run (q32.run (q65.run i)))) → ℝ⟩, (Fin (q4 (q23.run (q32.run (q65.run i)))) → (↥(q2 (q23.run (q32.run
                       (q65.run i)))) → Bool) × Bool) × ℝ⟩, Window.readout (q2 (q23.run (q32.run (q65.run i)))) p.2.1⟩) (fun i => (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr
                       (Window.render (q2 (q23.run (q32.run (q65.run i)))) p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run (q65.run i)))))) (Equiv.prodCongr (q66 i).2 (Equiv.refl Bool))) (q24
                       (q32.run (q65.run i)) (q66 i).1)), p.2.2)) q86 q116 :); (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q35 q37 q39 q69) _ q117 :) :); have q120 := (@opack_rep q32.stage Slots q38 (fun i => ipair q39 (ipair
                       (HEquiv.eval q40 (pickLane z i)) q41)) (fun i => ↥(q2 (q23.run (q32.run i))) × ((↥(q2 (q23.run (q32.run i))) → Bool) ≃ (↥(q2 (q23.run (q32.run i))) → Bool))) (fun i => (↥(q2 (q23.run (q32.run i))) → ℝ) × (Fin (q4
                       (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) × ℝ) (fun i i_1 => (Window.readout (q2 (q23.run (q32.run i))) p.2.1, DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i)))))
                       (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run i))) p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr i_1.2 (Equiv.refl Bool))) (q24
                       (q32.run i) i_1.1)), p.2.2)) q50 q62 q119 :); have q121 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr Slots q38) _ q42 _ (fun i i_1 => (Window.readout (q2 (q23.run (q32.run i))) p.2.1, DFunLike.coe
                       (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run i))) p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run
                       (q32.run i))))) (Equiv.prodCongr i_1.2 (Equiv.refl Bool))) (q24 (q32.run i) i_1.1)), p.2.2)) q63 q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) Slots _ i _ q33 q121 q34 :);
                       have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Slots q38 q42 i) _ q122 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run i))) → (↥(q2
                       (q23.run (q32.run i))) → Bool) × Bool) (@Transfer.Prog.models_empty q32.stage) q57 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q36 _ (fun i => ℝ) q127 (@Transfer.tr_std q32.stage Type ℝ) :);
                       have q129 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q128 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q124 _ (fun i => (Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run
                       (q32.run i))) → Bool) × Bool) × ℝ) q52 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (vector._proof_1 p.2.1) _ q43 :); have q132 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                       (fun ρ => ρ.1.2) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q35) q124) q39 (fun i => ⟨⟨PUnit.unit, ↥(q2 (q23.run
                       (q32.run i))) → ℝ⟩, (Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) × ℝ⟩) (fun i => Window.readout (q2 (q23.run (q32.run i))) p.2.1) q130 q131 :);
                       have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) q127 q57 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@relay._proof_1 Keys lanes (compress p.1)) _ (@Transfer.Prog.models_push _ _ _ q89 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ _ _ _ q53 q44) (@Transfer.Prog.rep_read _ _ _ _ _ _
                       (compress._proof_1 p.1) _ q43)) :); have q135 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) q40 (fun i => ⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, Fin (q4 (q23.run
                       (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run i))) p.1)
                       (Equiv.refl Bool))) q133 q134 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@isnd._proof_1 Keys q89 i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q33
                       (@Transfer.Prog.models_push _ _ _ q6 _ q89 _ _ q45 q48) q34) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ Keys _ (fun i => ↥(q2 (q23.run (q32.run i)))) q53 q44 :);
                       have q139 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q89 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q6
                       (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) (isnd i) (fun i => ⟨⟨PUnit.unit, q4 (q23.run (q32.run i))⟩, ↥(q2 (q23.run (q32.run i)))⟩) (fun i => (q33 i).2) q138 q137 :);
                       have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@relay._proof_1 Keys lanes (isnd i)) _ q139 :); have q141 := (@Transfer.Prog.models_push q32.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94
                       (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) (relay (isnd i)) (fun i => ⟨⟨PUnit.unit, Fin (q4 (q23.run
                       (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩) (fun i => Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i)))))
                       (Equiv.prodCongr (q33 i).2 (Equiv.refl Bool))) q133 q140 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 Keys GroupOnly i) _ (@Transfer.Prog.models_push _ _ _ _ _ i _ q33 q49 q34) :);
                       have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q20 _ (fun i => Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) q45 q57 :); have q144 := (Transfer.Prog.models_push _
                       (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q20) _ z _ (fun i => q24 (q32.run i)) q143 (Rep.reidx q25 q32) :); have q145 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
                       (fun ρ => ρ.1.1.2) Keys (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr Keys q20) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty Keys) q20) z) (ifst i) (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q23.run (q32.run i)))⟩, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run
                       (q32.run i))) → Bool) × Bool⟩, q24 (q32.run i)⟩) (fun i => (q33 i).1) q144 q142 :); have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 Keys q20 z (ifst i)) _ q145 :);
                       have q147 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                       ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) (relay (isnd i))) (ieval z (ifst i)) (fun i =>
                       ⟨⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q4
                       (q23.run (q32.run i))))) (Equiv.prodCongr (q33 i).2 (Equiv.refl Bool))⟩) (fun i => q24 (q32.run i) (q33 i).1) q141 q146 :); have q148 := (@Transfer.Prog.models_push q32.stage
                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q20 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q94 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                       (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q20) q40) (pickLane z i) (fun i => ⟨⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run
                       (q32.run i))) → Bool) × Bool⟩, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (Window.render (q2 (q23.run
                       (q32.run i))) p.1) (Equiv.refl Bool))⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (q33 i).2 (Equiv.refl Bool))) (q24 (q32.run i) (q33 i).1)) q135
                       (Transfer.Prog.rep_read _ _ _ _ _ q136 _ q147) :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q20 q20 q40 (pickLane z i)) _ q148 :); have q150 := (@Transfer.Prog.models_push q32.stage
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q20 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q20) q36) q125 (fun i =>
                       ⟨⟨PUnit.unit, Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool⟩, ℝ⟩) (fun i => DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (Window.render
                       (q2 (q23.run (q32.run i))) p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (q33 i).2 (Equiv.refl Bool))) (q24 (q32.run i)
                       (q33 i).1))) q128 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q36 _ q41 _ (fun i => p.2.2) q150 (@Transfer.tr_std q32.stage ℝ p.2.2) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _
                       (@ipair._proof_1 q20 q36 q125 q41) _ q151 :); have q153 := (@Transfer.Prog.models_push q32.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q124 (Transfer.Prog.push
                       ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q35 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q35) q124) q39) q126
                       (fun i => ⟨⟨⟨PUnit.unit, ↥(q2 (q23.run (q32.run i))) → ℝ⟩, (Fin (q4 (q23.run (q32.run i))) → (↥(q2 (q23.run (q32.run i))) → Bool) × Bool) × ℝ⟩, Window.readout (q2 (q23.run (q32.run i))) p.2.1⟩) (fun i => (DFunLike.coe
                       (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run (q32.run i))))) (Equiv.prodCongr (Window.render (q2 (q23.run (q32.run i))) p.1) (Equiv.refl Bool))) (DFunLike.coe (Equiv.arrowCongr (Equiv.refl (Fin (q4 (q23.run
                       (q32.run i))))) (Equiv.prodCongr (q33 i).2 (Equiv.refl Bool))) (q24 (q32.run i) (q33 i).1)), p.2.2)) q132 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q35 q124 q39 q126) _ q153 :);
                       have q155 := (Transfer.tr_eq _ _ (ieval q42 i) (ipair q39 q126) _ _ q123 q154 :); have q158 := (fun (q156 : ShelfModel.Sample) => q0 (q2 (q23.run (q32.run q156))) (q4 (q23.run (q32.run q156))) (q24 (q32.run q156))
                       (q33 q156) :); (Transfer.doneBase q32.stage _ (Transfer.finish _ _ q155 q158) :) :); (Transfer.discharge _ _ Slots _ _ q31 q160 :) :); (Transfer.discharge _ _ Samples _ _ q22 q161 :) :);
                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Window) q164 :)
                     exact Transfer.doneClose _ _ q166); clear z i; intro capture capture z i); rfl

lemma panel_sub (z : Samples) (p : Probe) (i : Slots) :
    model.sub c (sensor z p i) = rectangle c p (pickLane z i) := by
  rw [sensor_apply, sub]
  simp; rfl

lemma panels (s : model.Leaves c L) : Nonempty (Panels c s.action s.cheap) := by
  obtain ⟨p,hp⟩ := code
  obtain ⟨z,h⟩ := sample_pick (fun k => intersection c (p k).1 (p k).2)
    (by intros; (rename_i p4_1 p4_2; exact fun I => legal_intersection c (p p4_2).1 (p p4_2).2 I)) (fun k => intersection_unit c s.dim_pos _ _)
  have stat a b : sts (ravg fun i => intersection c a b (pickLane z i)) =
      sts (ravg (intersection c a b)) := by
    obtain ⟨k,hk⟩ := hp (a,b)
    simpa only [hk] using h k
  refine ⟨⟨fun a => s.leaf (sensor z a), s.dim_pos, ?_, ?_, fun a => s.mem _⟩⟩
  · intro a b
    rw [s.length, ← stat]
    simp_rw [panel_sub]
    rw [ravg_div _ (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (HX.Obj.Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (HX.Obj.Sub.legal_inf J) (legal_auto V J)) (Plot.app (legal_rectangle c a J)
      (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))
      (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool)))
      (fun ρ => (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
      (fixed ℕ) Transfer.Prog.empty lanes) Keys) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type)
      (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HPerm
      (Packet Keys))) J) ‹Plot x›))))) (Plot.app (legal_ieval_const z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push
      ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Keys) GroupOnly) J) ‹Plot x›))))))) (Plot.app (legal_rectangle c b J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ =>
      ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Lane Keys lanes)) (Lane Keys lanes)) J)
      (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × ((ρ.2 → Bool) ≃ (ρ.2 → Bool))) (fun ρ =>
      (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool) ≃ (Fin ρ.1.1.2 → (ρ.1.2 → Bool) × Bool)) (fun ρ => Equiv.arrowCongr (Equiv.refl (Fin ρ.1.1.2)) (Equiv.prodCongr ρ.2 (Equiv.refl Bool))) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) Keys) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) (HPerm (Packet Keys))) J) ‹Plot x›))))) (Plot.app (legal_ieval_const z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Keys) GroupOnly) J) ‹Plot x›))))))))]
    rfl
  · intro g a t
    exact s.equivariant g _ _ (fun i => by
      change sensor z _ (move _ i) = sensor z _ i
      rw [sensor_apply, sensor_apply, relay_one, pickLane_move])

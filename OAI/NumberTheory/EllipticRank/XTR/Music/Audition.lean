-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Music.Write
public import OAI.NumberTheory.EllipticRank.XTR.Sigma

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.Desk.Music
open OAI.NumberTheory.RankCircuits XTR HX HX.Obj
open NSA Growth ScaleSeq
set_option synthInstance.maxSize 4096

variable {p : Concert}
variable {G : Scale} [Big G] {k : HX.Sig G} {C : HX G k} {V : C.Obj}

open Classical in
/-- All packet permutations to test: menu ∪ bit permutations on packets. -/
def queue (p : Concert) : Menu p.I :=
  @Transfer.Prog.read ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))) (fun ρ => Finset
    (((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool))) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset
    (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))) => @Union.union (Finset (((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool))) (@Finset.instUnion
    (((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun (a : ((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) => fun
    (b : ((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) => @Fintype.decidableEqEquivFintype ((delta% (delta% (delta% ρ.1).1).2) → Bool) ((delta% (delta% (delta% ρ.1).1).2) → Bool) (fun
    (x14 : (delta% (delta% (delta% ρ.1).1).2) → Bool) => fun (x15 : (delta% (delta% (delta% ρ.1).1).2) → Bool) => @Fintype.decidablePiFintype (delta% (delta% (delta% ρ.1).1).2) (fun a => Bool) _ (@Fintype.ofFinite
    (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) x14 x15) (@Pi.instFintype (delta% (delta% (delta% ρ.1).1).2) (fun a => Bool) _ (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) _) a b)) (delta% ρ.2) (@Finset.image ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) (fun (a : ((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) => fun (b : ((delta% (delta% (delta% ρ.1).1).2) → Bool) ≃ ((delta% (delta% (delta% ρ.1).1).2) → Bool)) => @Fintype.decidableEqEquivFintype ((delta% (delta% (delta% ρ.1).1).2) → Bool) ((delta% (delta% (delta% ρ.1).1).2) → Bool) (fun (x14 : (delta% (delta% (delta% ρ.1).1).2) → Bool) => fun (x15 : (delta% (delta% (delta% ρ.1).1).2) → Bool) => @Fintype.decidablePiFintype (delta% (delta% (delta% ρ.1).1).2) (fun a => Bool) _ (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) x14 x15) (@Pi.instFintype (delta% (delta% (delta% ρ.1).1).2) (fun a => Bool) _ (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ ((delta% (delta% (delta% ρ.1).1).2) ≃ (delta% (delta% (delta% ρ.1).1).2)) (@Equiv.instFintype (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) _ _ (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) × Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)))))) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite (delta% ρ.2) }) => Finset (((delta% (delta% ρ.1).2) → Bool) ≃ ((delta% (delta% ρ.1).2) → Bool))) (Menu (delta% p.1)) (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite (delta% ρ.2)) (HFinite p.I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) (GermKit.U.standard Type) Transfer.Prog.empty (delta% p.1)) (by
      (set_option backward.isDefEq.respectTransparency false in
       exact Concert.finite p))) (delta% p.4)) (Menu p.I) (by
      (set_option backward.isDefEq.respectTransparency false in
       let qq4 := GermKit.U.standard Type
       have qq29 := Concert.finite p
       have qq36 := fun (qq1 : ShelfModel.Stage) => have qq34 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 p.I qq2) => have qq5 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
         (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ qq4 _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq32 := (fun (qq6 : Reidx qq1) (qq7 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq6.run i))) =>
         have qq8 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ p.I _ (fun i => qq2 (qq6.run i)) (@Transfer.Prog.models_empty qq6.stage) (Rep.reidx qq3 qq6) :); have qq9 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _
         (fun i => Bool) qq8 (@Transfer.tr_std qq6.stage Type Bool) :); have qq10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq9 :); have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i =>
         qq2 (qq6.run i) → Bool) (@Transfer.Prog.models_empty qq6.stage) qq10 :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq2 (qq6.run i) → Bool) qq11 qq10 :);
         have qq13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (HPerm (Packet p.I)) _ (fun i => (qq2 (qq6.run i) → Bool) ≃ (qq2 (qq6.run i) → Bool))
         (@Transfer.Prog.models_empty qq6.stage) qq13 :); have qq15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq14 :); have qq31 := (fun (qq16 : Reidx qq6.stage) (qq17 : (i : ShelfModel.Sample) → Finset ((qq2 (qq6.run
         (qq16.run i)) → Bool) ≃ (qq2 (qq6.run (qq16.run i)) → Bool))) (qq18 : Rep qq16.stage p.menu qq17) => have qq20 := (fun (qq19 : ShelfModel.Sample) => qq7 (qq16.run qq19) :); have qq21 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) qq4 _ p.I _ (fun i => qq2 (qq6.run (qq16.run i))) (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq3 qq6) qq16) :); have qq22 := (@Transfer.Prog.models_assumeProof qq16.stage ((_ : PUnit.{1}) × Type) (fun ρ =>
         Finite ρ.2) _ (Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty p.I) (Concert.finite p) (fun i => ⟨PUnit.unit, qq2 (qq6.run (qq16.run i))⟩) qq20 qq21 :); have qq23 := (Transfer.Prog.models_push _ (fun ρ =>
         Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ qq17 qq22 qq18 :); have qq24 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq2 (qq6.run (qq16.run i)) → Bool)
         (@Transfer.Prog.models_empty qq16.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ _ _ _ (@Transfer.Prog.models_empty qq16.stage)
         (Rep.reidx (Rep.reidx qq3 qq6) qq16)) (@Transfer.tr_std _ Type Bool))) :); have qq25 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq2 (qq6.run (qq16.run i)) → Bool) qq24
         (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ _ _ _ (@Transfer.Prog.models_empty qq16.stage) (Rep.reidx (Rep.reidx qq3 qq6) qq16))
         (@Transfer.tr_std _ Type Bool))) :); have qq26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq25 :); have qq27 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (HPerm (Packet p.I)) _ (fun i => (qq2 (qq6.run
         (qq16.run i)) → Bool) ≃ (qq2 (qq6.run (qq16.run i)) → Bool)) (@Transfer.Prog.models_empty qq16.stage) qq26 :); have qq28 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq27 :);
         have qq30 := (@Transfer.Prog.fits qq16.stage ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun
         (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun
         (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x12 : ρ.1.1.2 → Bool) => fun (x13 : ρ.1.1.2 → Bool) =>
         @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x12 x13) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2)
         ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun
         (x12 : ρ.1.1.2 → Bool) => fun (x13 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x12 x13) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) _
         (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 _ _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2)
         (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) (Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I)
         (Transfer.Prog.assumeProof ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.2) (HFinite p.I) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) qq4 Transfer.Prog.empty p.I) qq29) p.menu) (Menu p.I)
         (fun i => ⟨⟨⟨PUnit.unit, qq2 (qq6.run (qq16.run i))⟩, qq7 (qq16.run i)⟩, qq17 i⟩) qq23 qq28 :); (Transfer.doneBase qq16.stage _ qq30 :) :); (Transfer.discharge _ _ (Menu p.I) _ _ qq15 qq31 :) :); (Transfer.dischargeProof _ _ _
         (Concert.finite p) _ qq5 qq32 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq34 :)
       exact Transfer.doneClose _ _ qq36))

abbrev Queue (p : Concert) := ISub (HFinset.pred (queue p))

theorem queue_card :
    hcard (Queue p) ≤ HFinset.card p.menu + (hcard p.I)^(hcard p.I) := by
  rw [Queue,HFinset.hcard_sub]
  unfold queue
  have i := p.finite
  (suffices qqq0 : ∀ (capture : Type), (Finite capture) → ∀ (x5 : Finite capture), ∀ (x6 : Finset ((capture → Bool) ≃ (capture → Bool))), @LE.le ℕ _ (@Finset.card ((capture → Bool) ≃ (capture → Bool)) (@Union.union (Finset
     ((capture → Bool) ≃ (capture → Bool))) (@Finset.instUnion ((capture → Bool) ≃ (capture → Bool)) (fun (a : (capture → Bool) ≃ (capture → Bool)) => fun (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype
     (capture → Bool) (capture → Bool) (fun (x9 : capture → Bool) => fun (x10 : capture → Bool) => @Fintype.decidablePiFintype capture (fun a => Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩)) x9 x10)
     (@Pi.instFintype capture (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩)) _) a b)) x6 (@Finset.image (capture ≃ capture)
     ((capture → Bool) ≃ (capture → Bool)) (fun (a : (capture → Bool) ≃ (capture → Bool)) => fun (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype (capture → Bool) (capture → Bool) (fun (x9 : capture → Bool) =>
     fun (x10 : capture → Bool) => @Fintype.decidablePiFintype capture (fun a => Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩)) x9 x10) (@Pi.instFintype capture (fun a => Bool) (fun a b =>
     Classical.propDecidable (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩)) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (capture ≃ capture)
     (@Equiv.instFintype capture capture (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩)) (@Fintype.ofFinite capture
     (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x5⟩, x6⟩))))))) (Finset.card x6 + Nat.card capture ^ Nat.card capture) from (by
      set_option backward.isDefEq.respectTransparency false in
      let qq4 := GermKit.U.standard Type
      let qq22 := Packet p.I
      let qq23 := HPerm qq22
      let qq24 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) qq4 Transfer.Prog.empty p.I
      have qq25 := Concert.finite p
      let qq26 := Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) (Transfer.Prog.assumeProof
        ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.2) (HFinite p.I) qq24 qq25) p.menu
      have qq59 := fun (qq27 : ShelfModel.Stage) => have qq57 := (fun (qq28 : ShelfModel.Sample → Type) (qq29 : Rep qq27 p.I qq28) => have qq30 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp qq27 _ _ _ _
        (@Transfer.Prog.models_push qq27 (PUnit.{1}) _ qq4 _ _ _ qq28 (@Transfer.Prog.models_empty qq27) qq29)) :); have qq56 := (fun (qq31 : Reidx qq27) (qq32 : ∀ (i : ShelfModel.Sample), Finite (qq28 (qq31.run i))) =>
        have qq33 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ p.I _ (fun i => qq28 (qq31.run i)) (@Transfer.Prog.models_empty qq31.stage) (Rep.reidx qq29 qq31) :); have qq34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq4 _ Bit _ (fun i => Bool) qq33 (@Transfer.tr_std qq31.stage Type Bool) :); have qq35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq34 :); have qq36 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _
        (Packet p.I) _ (fun i => qq28 (qq31.run i) → Bool) (@Transfer.Prog.models_empty qq31.stage) qq35 :); have qq37 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq28 (qq31.run i) → Bool) qq36 qq35 :);
        have qq38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq37 :); have qq39 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (HPerm (Packet p.I)) _ (fun i => (qq28 (qq31.run i) → Bool) ≃ (qq28 (qq31.run i) → Bool))
        (@Transfer.Prog.models_empty qq31.stage) qq38 :); have qq40 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq39 :); have qq55 := (fun (qq41 : Reidx qq31.stage) (qq42 : (i : ShelfModel.Sample) → Finset ((qq28 (qq31.run
        (qq41.run i)) → Bool) ≃ (qq28 (qq31.run (qq41.run i)) → Bool))) (qq43 : Rep qq41.stage p.menu qq42) => have qq45 := (fun (qq44 : ShelfModel.Sample) => qq32 (qq41.run qq44) :); have qq46 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) qq4 _ p.I _ (fun i => qq28 (qq31.run (qq41.run i))) (@Transfer.Prog.models_empty qq41.stage) (Rep.reidx (Rep.reidx qq29 qq31) qq41) :); have qq47 := (@Transfer.Prog.models_assumeProof qq41.stage ((_ : PUnit.{1}) × Type)
        (fun ρ => Finite ρ.2) _ qq24 qq25 (fun i => ⟨PUnit.unit, qq28 (qq31.run (qq41.run i))⟩) qq45 qq46 :); have qq48 := (Transfer.Prog.models_push _ (fun ρ => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool)))
        (Menu p.I) _ p.menu _ qq42 qq47 qq43 :); have qq49 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq22 _ (fun i => qq28 (qq31.run (qq41.run i)) → Bool) (@Transfer.Prog.models_empty qq41.stage)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ _ _ _ (@Transfer.Prog.models_empty qq41.stage) (Rep.reidx (Rep.reidx qq29 qq31) qq41))
        (@Transfer.tr_std _ Type Bool))) :); have qq50 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq22 _ (fun i => qq28 (qq31.run (qq41.run i)) → Bool) qq49 (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ _ _ qq4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ _ _ _ (@Transfer.Prog.models_empty qq41.stage) (Rep.reidx (Rep.reidx qq29 qq31) qq41)) (@Transfer.tr_std _ Type Bool))) :);
        have qq51 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq50 :); have qq52 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq23 _ (fun i => (qq28 (qq31.run (qq41.run i)) → Bool) ≃ (qq28 (qq31.run
        (qq41.run i)) → Bool)) (@Transfer.Prog.models_empty qq41.stage) qq51 :); have qq53 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq52 :); have qq54 := (@Transfer.Prog.fits qq41.stage
        ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset
        ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun
        (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x13 : ρ.1.1.2 → Bool) => fun (x14 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _
        (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x13 x14) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2)
        ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun
        (x13 : ρ.1.1.2 → Bool) => fun (x14 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x13 x14) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable
        (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) (fun a b =>
        Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) qq26 (Menu p.I) (fun i => ⟨⟨⟨PUnit.unit, qq28 (qq31.run (qq41.run i))⟩, qq32 (qq41.run i)⟩, qq42 i⟩) qq48 qq53 :);
        (Transfer.doneBase qq41.stage _ qq54 :) :); (Transfer.discharge _ _ (Menu p.I) _ _ qq40 qq55 :) :); (Transfer.dischargeProof _ _ _ qq25 _ qq30 qq56 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq27 (Type 1) Type) qq57 :)
      have qq60 := Transfer.doneClose _ _ qq59
      let qq61 := @Transfer.Prog.read ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun
        (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun
        (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x15 : ρ.1.1.2 → Bool) => fun (x16 : ρ.1.1.2 → Bool) =>
        @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x15 x16) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2
        (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2) ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool)
        (ρ.1.1.2 → Bool) (fun (x15 : ρ.1.1.2 → Bool) => fun (x16 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x15 x16) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b =>
        Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable
        (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) qq26 (Menu p.I) qq60
      let qq78 := hcard p.I
      let qq79 := qq78 ^ qq78
      have qq80 := @instAddHy._proof_1 ℕ instAddNat (HFinset.card p.menu) qq79
      have qq101 := fun (qq1 : ShelfModel.Stage) => have qq99 := (fun (qq2 : ShelfModel.Sample → Type) (qq3 : Rep qq1 p.I qq2) => have qq5 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp qq1 _ _ _ _
        (@Transfer.Prog.models_push qq1 (PUnit.{1}) _ qq4 _ _ _ qq2 (@Transfer.Prog.models_empty qq1) qq3)) :); have qq98 := (fun (qq6 : Reidx qq1) (qq7 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq6.run i))) => have qq8 := (Transfer.tr_fact
        (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ qq4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx qq1 qq4 _ p.I qq2 qq3 qq6))) :); have qq96 := (fun (qq9 : Reidx qq6.stage)
        (qq10 : ∀ (i : ShelfModel.Sample), Finite (qq2 (qq6.run (qq9.run i)))) => have qq11 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ p.I _ (fun i => qq2 (qq6.run (qq9.run i))) (@Transfer.Prog.models_empty qq9.stage) (Rep.reidx
        (Rep.reidx qq3 qq6) qq9) :); have qq12 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq11 (@Transfer.tr_std qq9.stage Type Bool) :); have qq13 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ qq12 :); have qq14 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq2 (qq6.run (qq9.run i)) → Bool) (@Transfer.Prog.models_empty qq9.stage) qq13 :);
        have qq15 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (Packet p.I) _ (fun i => qq2 (qq6.run (qq9.run i)) → Bool) qq14 qq13 :); have qq16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq15 :);
        have qq17 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ (HPerm (Packet p.I)) _ (fun i => (qq2 (qq6.run (qq9.run i)) → Bool) ≃ (qq2 (qq6.run (qq9.run i)) → Bool)) (@Transfer.Prog.models_empty qq9.stage) qq16 :);
        have qq18 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ qq17 :); have qq95 := (fun (qq19 : Reidx qq9.stage) (qq20 : (i : ShelfModel.Sample) → Finset ((qq2 (qq6.run (qq9.run (qq19.run i))) → Bool) ≃ (qq2 (qq6.run
        (qq9.run (qq19.run i))) → Bool))) (qq21 : Rep qq19.stage p.menu qq20) => have qq62 := (Rep.reidx (Rep.reidx (Rep.reidx qq3 qq6) qq9) qq19 :); have qq63 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ p.I _ (fun i => qq2
        (qq6.run (qq9.run (qq19.run i)))) (@Transfer.Prog.models_empty qq19.stage) qq62 :); have qq64 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ Bit _ (fun i => Bool) qq63 (@Transfer.tr_std qq19.stage Type Bool) :);
        have qq65 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ qq64 :); have qq66 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq22 _ (fun i => qq2 (qq6.run (qq9.run (qq19.run i))) → Bool)
        (@Transfer.Prog.models_empty qq19.stage) qq65 :); have qq67 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq22 _ (fun i => qq2 (qq6.run (qq9.run (qq19.run i))) → Bool) qq66 qq65 :); have qq68 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ qq67 :); have qq69 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ qq23 _ (fun i => (qq2 (qq6.run (qq9.run (qq19.run i))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run i))) → Bool))
        (@Transfer.Prog.models_empty qq19.stage) qq68 :); have qq71 := (fun (qq70 : ShelfModel.Sample) => qq10 (qq19.run qq70) :); have qq72 := (Transfer.Prog.models_push _ (fun ρ => Type) qq4 _ p.I _ (fun i => qq2 (qq6.run (qq9.run
        (qq19.run i)))) (@Transfer.Prog.models_empty qq19.stage) qq62 :); have qq73 := (@Transfer.Prog.models_assumeProof qq19.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ qq24 qq25 (fun i => ⟨PUnit.unit, qq2 (qq6.run (qq9.run
        (qq19.run i)))⟩) qq71 qq72 :); have qq74 := (Transfer.Prog.models_push _ (fun ρ => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ qq20 qq73 qq21 :); have qq75 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2)
        (HFinset qq23) _ qq61 _ (fun (x45 : ShelfModel.Sample) => @Union.union (Finset ((qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool))) (@Finset.instUnion ((qq2 (qq6.run (qq9.run
        (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) (fun (a : (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) => fun (b : (qq2 (qq6.run (qq9.run
        (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) => @Fintype.decidableEqEquivFintype (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) (fun (x48 : qq2 (qq6.run
        (qq9.run (qq19.run x45))) → Bool) => fun (x49 : qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) => @Fintype.decidablePiFintype (qq2 (qq6.run (qq9.run (qq19.run x45)))) (fun a => Bool) _ (Fintype.ofFinite (qq2 (qq6.run (qq9.run
        (qq19.run x45))))) x48 x49) (@Pi.instFintype (qq2 (qq6.run (qq9.run (qq19.run x45)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x45))))) _) a b)) (qq20 x45)
        (@Finset.image (qq2 (qq6.run (qq9.run (qq19.run x45))) ≃ qq2 (qq6.run (qq9.run (qq19.run x45)))) ((qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) (fun (a : (qq2 (qq6.run (qq9.run
        (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) => fun (b : (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool)) => @Fintype.decidableEqEquivFintype (qq2
        (qq6.run (qq9.run (qq19.run x45))) → Bool) (qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) (fun (x48 : qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) => fun (x49 : qq2 (qq6.run (qq9.run (qq19.run x45))) → Bool) =>
        @Fintype.decidablePiFintype (qq2 (qq6.run (qq9.run (qq19.run x45)))) (fun a => Bool) _ (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x45))))) x48 x49) (@Pi.instFintype (qq2 (qq6.run (qq9.run (qq19.run x45)))) (fun a => Bool)
        (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x45))))) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (qq2 (qq6.run (qq9.run (qq19.run x45))) ≃ qq2 (qq6.run
        (qq9.run (qq19.run x45)))) (@Equiv.instFintype (qq2 (qq6.run (qq9.run (qq19.run x45)))) (qq2 (qq6.run (qq9.run (qq19.run x45)))) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
        (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x45))))) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x45))))))))) qq69 (Transfer.Prog.rep_read _ _ _ _ _ qq60 _ qq74) :); have qq76 := (Transfer.Prog.rep_read _ _ _ _ _
        (@HFinset.card._proof_1 qq23 qq61) _ qq75 :); have qq77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (HFinset.card qq61) _ (fun (x47 : ShelfModel.Sample) => @Finset.card ((qq2 (qq6.run (qq9.run
        (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) (@Union.union (Finset ((qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool))) (@Finset.instUnion ((qq2 (qq6.run
        (qq9.run (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) (fun (a : (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) => fun (b : (qq2 (qq6.run (qq9.run
        (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) => @Fintype.decidableEqEquivFintype (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) (fun (x50 : qq2 (qq6.run
        (qq9.run (qq19.run x47))) → Bool) => fun (x51 : qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) => @Fintype.decidablePiFintype (qq2 (qq6.run (qq9.run (qq19.run x47)))) (fun a => Bool) _ (Fintype.ofFinite (qq2 (qq6.run (qq9.run
        (qq19.run x47))))) x50 x51) (@Pi.instFintype (qq2 (qq6.run (qq9.run (qq19.run x47)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x47))))) _) a b)) (qq20 x47)
        (@Finset.image (qq2 (qq6.run (qq9.run (qq19.run x47))) ≃ qq2 (qq6.run (qq9.run (qq19.run x47)))) ((qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) (fun (a : (qq2 (qq6.run (qq9.run
        (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) => fun (b : (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) ≃ (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool)) => @Fintype.decidableEqEquivFintype (qq2
        (qq6.run (qq9.run (qq19.run x47))) → Bool) (qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) (fun (x50 : qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) => fun (x51 : qq2 (qq6.run (qq9.run (qq19.run x47))) → Bool) =>
        @Fintype.decidablePiFintype (qq2 (qq6.run (qq9.run (qq19.run x47)))) (fun a => Bool) _ (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x47))))) x50 x51) (@Pi.instFintype (qq2 (qq6.run (qq9.run (qq19.run x47)))) (fun a => Bool)
        (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x47))))) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (qq2 (qq6.run (qq9.run (qq19.run x47))) ≃ qq2 (qq6.run
        (qq9.run (qq19.run x47)))) (@Equiv.instFintype (qq2 (qq6.run (qq9.run (qq19.run x47)))) (qq2 (qq6.run (qq9.run (qq19.run x47)))) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
        (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x47))))) (Fintype.ofFinite (qq2 (qq6.run (qq9.run (qq19.run x47)))))))))) (@Transfer.Prog.models_empty qq19.stage) qq76 :); have qq81 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) (HFinset qq23) _ p.menu _ qq20 qq69 qq21 :); have qq82 := (Transfer.Prog.rep_read _ _ _ _ _ (@HFinset.card._proof_1 qq23 p.menu) _ qq81 :); have qq83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HFinset.card p.menu) _ (fun i => Finset.card (qq20 i)) (@Transfer.Prog.models_empty qq19.stage) qq82 :); have qq84 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 p.I) _ qq63 :); have qq85 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ qq78 _ (fun i => Nat.card (qq2 (qq6.run (qq9.run (qq19.run i))))) (@Transfer.Prog.models_empty qq19.stage) qq84 :); have qq86 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq78 _ (fun i =>
        Nat.card (qq2 (qq6.run (qq9.run (qq19.run i))))) qq85 qq84 :); have qq87 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow qq78 qq78) _ qq86 :); have qq88 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ qq79 _ (fun i => Nat.card (qq2 (qq6.run (qq9.run (qq19.run i)))) ^ Nat.card (qq2 (qq6.run (qq9.run (qq19.run i))))) qq83 qq87 :); have qq89 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (HFinset.card p.menu + qq79) _ (fun i => Finset.card (qq20 i) + Nat.card (qq2 (qq6.run (qq9.run (qq19.run i)))) ^ Nat.card (qq2 (qq6.run (qq9.run (qq19.run i))))) qq77 (Transfer.Prog.rep_read _ _ _ _ _ qq80 _ qq88) :);
        have qq90 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq89 :); have qq93 := (fun (qq91 : ShelfModel.Sample) => qqq0 _ (qq7 (qq9.run (qq19.run qq91))) (qq10 (qq19.run qq91)) (qq20 qq91) :);
        (Transfer.doneBase qq19.stage _ (Transfer.finish _ _ qq90 qq93) :) :); (Transfer.discharge _ _ (Menu p.I) _ _ qq18 qq95 :) :); (Transfer.dischargeProof _ _ _ (id (Concert.finite p)) _ qq8 qq96 :) :);
        (Transfer.dischargeProof _ _ _ i _ qq5 qq98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 (Type 1) Type) qq99 :)
      exact Transfer.doneClose _ _ qq101); clear i; intro capture i capture capture)
  classical
  let := @Fintype.ofFinite _ i
  refine (Finset.card_union_le ..).trans (add_le_add le_rfl
    (Finset.card_image_le.trans ?_))
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Nat.card_fun]
  exact Nat.card_le_card_of_injective _ Equiv.coe_fn_injective

theorem menu_queue (g) (m : g ∈ p.menu) : g ∈ queue p := by
  unfold queue; (suffices q0 : ∀ (capture : Type), ∀ (x5 : Finset ((capture → Bool) ≃ (capture → Bool))), ∀ (x6 : (capture → Bool) ≃ (capture → Bool)), (x6 ∈ x5) → ∀ (x8 : Finite capture), @Membership.mem
                   ((capture → Bool) ≃ (capture → Bool)) (Finset ((capture → Bool) ≃ (capture → Bool))) _ (@Union.union (Finset ((capture → Bool) ≃ (capture → Bool))) (@Finset.instUnion ((capture → Bool) ≃ (capture → Bool)) (fun
                   (a : (capture → Bool) ≃ (capture → Bool)) => fun (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype (capture → Bool) (capture → Bool) (fun (x11 : capture → Bool) => fun (x12 : capture → Bool) =>
                   @Fintype.decidablePiFintype capture (fun a => Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)) x11 x12) (@Pi.instFintype capture (fun a => Bool) (fun a b => Classical.propDecidable
                   (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)) _) a b)) x5 (@Finset.image (capture ≃ capture) ((capture → Bool) ≃ (capture → Bool)) (fun
                   (a : (capture → Bool) ≃ (capture → Bool)) => fun (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype (capture → Bool) (capture → Bool) (fun (x11 : capture → Bool) => fun (x12 : capture → Bool) =>
                   @Fintype.decidablePiFintype capture (fun a => Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)) x11 x12) (@Pi.instFintype capture (fun a => Bool) (fun a b => Classical.propDecidable
                   (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (capture ≃ capture) (@Equiv.instFintype capture capture
                   (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)) (@Fintype.ofFinite capture (queue._proof_1
                   ⟨⟨⟨PUnit.unit, capture⟩, x8⟩, x5⟩)))))) x6 from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := GermKit.U.standard Type
                    let q19 := Packet p.I
                    let q26 := HPerm q19
                    let q70 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty p.I
                    have q78 := Concert.finite p
                    let q79 := Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) (Transfer.Prog.assumeProof
                      ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.2) (HFinite p.I) q70 q78) p.menu
                    have q86 := fun (q50 : ShelfModel.Stage) => have q84 := (fun (q51 : ShelfModel.Sample → Type) (q52 : Rep q50 p.I q51) => have q53 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp q50 _ _ _ _
                      (@Transfer.Prog.models_push q50 (PUnit.{1}) _ q4 _ _ _ q51 (@Transfer.Prog.models_empty q50) q52)) :); have q82 := (fun (q54 : Reidx q50) (q55 : ∀ (i : ShelfModel.Sample), Finite (q51 (q54.run i))) =>
                      have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q51 (q54.run i)) (@Transfer.Prog.models_empty q54.stage) (Rep.reidx q52 q54) :); have q57 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ Bit _ (fun i => Bool) q56 (@Transfer.tr_std q54.stage Type Bool) :); have q58 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q57 :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                      (Packet p.I) _ (fun i => q51 (q54.run i) → Bool) (@Transfer.Prog.models_empty q54.stage) q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet p.I) _ (fun i => q51
                      (q54.run i) → Bool) q59 q58 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm (Packet p.I)) _ (fun i => (q51
                      (q54.run i) → Bool) ≃ (q51 (q54.run i) → Bool)) (@Transfer.Prog.models_empty q54.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q62 :); have q81 := (fun (q64 : Reidx q54.stage)
                      (q65 : (i : ShelfModel.Sample) → Finset ((q51 (q54.run (q64.run i)) → Bool) ≃ (q51 (q54.run (q64.run i)) → Bool))) (q66 : Rep q64.stage p.menu q65) => have q68 := (fun (q67 : ShelfModel.Sample) => q55 (q64.run q67) :);
                      have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q51 (q54.run (q64.run i))) (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q52 q54) q64) :);
                      have q71 := (@Transfer.Prog.models_assumeProof q64.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q70 (Concert.finite p) (fun i => ⟨PUnit.unit, q51 (q54.run (q64.run i))⟩) q68 q69 :);
                      have q72 := (Transfer.Prog.models_push _ (fun ρ => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ q65 q71 q66 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q51
                      (q54.run (q64.run i)) → Bool) (@Transfer.Prog.models_empty q64.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                      (@Transfer.Prog.models_empty q64.stage) (Rep.reidx (Rep.reidx q52 q54) q64)) (@Transfer.tr_std _ Type Bool))) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q51 (q54.run
                      (q64.run i)) → Bool) q73 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q64.stage) (Rep.reidx
                      (Rep.reidx q52 q54) q64)) (@Transfer.tr_std _ Type Bool))) :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i =>
                      (q51 (q54.run (q64.run i)) → Bool) ≃ (q51 (q54.run (q64.run i)) → Bool)) (@Transfer.Prog.models_empty q64.stage) q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q76 :);
                      have q80 := (@Transfer.Prog.fits q64.stage ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun
                      (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion
                      ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun
                      (x12 : ρ.1.1.2 → Bool) => fun (x13 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x12 x13) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b =>
                      Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2) ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun
                      (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x12 : ρ.1.1.2 → Bool) => fun (x13 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a =>
                      Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x12 x13) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x
                      (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2)
                      (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) q79 (Menu p.I) (fun i => ⟨⟨⟨PUnit.unit, q51 (q54.run (q64.run i))⟩, q55 (q64.run i)⟩, q65 i⟩) q72 q77 :); (Transfer.doneBase q64.stage _ q80 :) :); (Transfer.discharge _ _
                      (Menu p.I) _ _ q63 q81 :) :); (Transfer.dischargeProof _ _ _ (Concert.finite p) _ q53 q82 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q50 (Type 1) Type) q84 :)
                    have q91 := Transfer.doneClose _ _ q86
                    have q105 := fun (q1 : ShelfModel.Stage) => have q103 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 p.I q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ q2
                      (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q5 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 → ρ.2) _ _ q6 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet p.I) _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1) q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ (Packet p.I) _ (fun i => q2 i → Bool) q8 q7 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm
                      (Packet p.I)) _ (fun i => (q2 i → Bool) ≃ (q2 i → Bool)) (@Transfer.Prog.models_empty q1) q10 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q11 :); have q102 := (fun (q13 : Reidx q1)
                      (q14 : (i : ShelfModel.Sample) → Finset ((q2 (q13.run i) → Bool) ≃ (q2 (q13.run i) → Bool))) (q15 : Rep q13.stage p.menu q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2
                      (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q16 (@Transfer.tr_std q13.stage Type Bool) :);
                      have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q2 (q13.run i) → Bool)
                      (@Transfer.Prog.models_empty q13.stage) q18 :); have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q2 (q13.run i) → Bool) q20 q18 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ =>
                      ρ.1.2 ≃ ρ.2) _ _ q21 :); have q101 := (fun (q23 : Reidx q13.stage) (q24 : (i : ShelfModel.Sample) → (q2 (q13.run (q23.run i)) → Bool) ≃ (q2 (q13.run (q23.run i)) → Bool)) (q25 : Rep q23.stage g q24) =>
                      have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2 (q13.run (q23.run i))) (@Transfer.Prog.models_empty q23.stage) (Rep.reidx (Rep.reidx q3 q13) q23) :);
                      have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q27 (@Transfer.tr_std q23.stage Type Bool) :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q28 :);
                      have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q2 (q13.run (q23.run i)) → Bool) (@Transfer.Prog.models_empty q23.stage) q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ q19 _ (fun i => q2 (q13.run (q23.run i)) → Bool) q30 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q31 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _
                      (fun i => (q2 (q13.run (q23.run i)) → Bool) ≃ (q2 (q13.run (q23.run i)) → Bool)) (@Transfer.Prog.models_empty q23.stage) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q26) _ p.menu _
                      (fun i => q14 (q23.run i)) q33 (@Rep.reidx _ _ _ p.menu q14 q15 q23) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q26 _ g _ q24 q34 q25 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ =>
                      ρ.2 ∈ ρ.1.2) _ _ q35 :); have q100 := (fun (q37 : Reidx q23.stage) (q38 : ∀ (i : ShelfModel.Sample), q24 (q37.run i) ∈ q14 (q23.run (q37.run i))) => have q39 := (Transfer.tr_fact (IsHFinite p.I) _
                      (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ p.I _ (Rep.reidx (Rep.reidx q3 q13) q23) q37))) :); have q98 := (fun
                      (q40 : Reidx q37.stage) (q41 : ∀ (i : ShelfModel.Sample), Finite (q2 (q13.run (q23.run (q37.run (q40.run i)))))) => have q42 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q13) q23) q37) q40 :);
                      have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2 (q13.run (q23.run (q37.run (q40.run i))))) (@Transfer.Prog.models_empty q40.stage) q42 :); have q44 := (Transfer.Prog.models_push _
                      (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q43 (@Transfer.tr_std q40.stage Type Bool) :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ q19 _ (fun i => q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) (@Transfer.Prog.models_empty q40.stage) q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q19 _ (fun i => q2 (q13.run
                      (q23.run (q37.run (q40.run i)))) → Bool) q46 q45 :); have q48 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q26 _ (fun i => (q2
                      (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) (@Transfer.Prog.models_empty q40.stage) q48 :); have q87 := (@Transfer.Prog.models_assumeProof q40.stage
                      ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q70 q78 (fun i => ⟨PUnit.unit, q2 (q13.run (q23.run (q37.run (q40.run i))))⟩) q41 (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ p.I _ _
                      (@Transfer.Prog.models_empty q40.stage) q42) :); have q88 := (Rep.reidx (@Rep.reidx _ _ _ p.menu _ (@Rep.reidx _ _ _ p.menu q14 q15 q23) q37) q40 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Finset
                      ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ (fun i => q14 (q23.run (q37.run (q40.run i)))) q87 q88 :); have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q86) _ q89 :);
                      have q92 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q26) _ (@Transfer.Prog.read ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset
                      ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)))
                      (@Finset.instUnion ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool)
                      (ρ.1.1.2 → Bool) (fun (x16 : ρ.1.1.2 → Bool) => fun (x17 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x16 x17) (@Pi.instFintype ρ.1.1.2 (fun a => Bool)
                      (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2) ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun
                      (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x16 : ρ.1.1.2 → Bool) => fun (x17 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a =>
                      Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x16 x17) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x
                      (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2)
                      (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) q79 (Menu p.I) q91) _ (fun (i : ShelfModel.Sample) => @Union.union (Finset ((q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run
                      (q40.run i)))) → Bool))) (@Finset.instUnion ((q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) (fun (a : (q2 (q13.run (q23.run (q37.run
                      (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) => fun (b : (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) =>
                      @Fintype.decidableEqEquivFintype (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) (fun (x66 : q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) => fun
                      (x67 : q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) => @Fintype.decidablePiFintype (q2 (q13.run (q23.run (q37.run (q40.run i))))) (fun a => Bool) _ (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run
                      (q40.run i)))))) x66 x67) (@Pi.instFintype (q2 (q13.run (q23.run (q37.run (q40.run i))))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run
                      (q40.run i)))))) _) a b)) (q14 (q23.run (q37.run (q40.run i)))) (@Finset.image (q2 (q13.run (q23.run (q37.run (q40.run i)))) ≃ q2 (q13.run (q23.run (q37.run (q40.run i))))) ((q2 (q13.run (q23.run (q37.run
                      (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) (fun (a : (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) => fun (b : (q2
                      (q13.run (q23.run (q37.run (q40.run i)))) → Bool) ≃ (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool)) => @Fintype.decidableEqEquivFintype (q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) (q2 (q13.run (q23.run
                      (q37.run (q40.run i)))) → Bool) (fun (x66 : q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) => fun (x67 : q2 (q13.run (q23.run (q37.run (q40.run i)))) → Bool) => @Fintype.decidablePiFintype (q2 (q13.run (q23.run
                      (q37.run (q40.run i))))) (fun a => Bool) _ (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run (q40.run i)))))) x66 x67) (@Pi.instFintype (q2 (q13.run (q23.run (q37.run (q40.run i))))) (fun a => Bool) (fun a b =>
                      Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run (q40.run i)))))) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (q2 (q13.run (q23.run (q37.run
                      (q40.run i)))) ≃ q2 (q13.run (q23.run (q37.run (q40.run i))))) (@Equiv.instFintype (q2 (q13.run (q23.run (q37.run (q40.run i))))) (q2 (q13.run (q23.run (q37.run (q40.run i))))) (fun a b => Classical.propDecidable
                      (a = b)) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run (q40.run i)))))) (Fintype.ofFinite (q2 (q13.run (q23.run (q37.run (q40.run i)))))))))) q49 q90 :);
                      have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) q26 _ g _ (fun i => q24 (q37.run (q40.run i))) q92 (@Rep.reidx _ q26 _ g _ (@Rep.reidx _ q26 _ g q24 q25 q37) q40) :); have q94 := (Transfer.Prog.tr_readProp _
                      (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q93 :); have q96 := (fun (q95 : ShelfModel.Sample) => q0 _ _ _ (q38 (q40.run q95)) (q41 q95) :); (Transfer.doneBase q40.stage _ (Transfer.finish _ _ q94 q96) :) :);
                      (Transfer.dischargeProof _ _ _ (id (Concert.finite p)) _ q39 q98 :) :); (Transfer.dischargeProof _ _ _ m _ q36 q100 :) :); (Transfer.discharge _ _ q26 _ _ q22 q101 :) :); (Transfer.discharge _ _
                      (Menu p.I) _ _ q12 q102 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q103 :)
                    exact Transfer.doneClose _ _ q105); clear g m; intro capture capture g m capture); simp [m]

theorem sew_queue (g : HPerm p.I) : sew g ∈ queue p := by
  unfold queue; (suffices q0 : ∀ (capture : Type), ∀ (x4 : Finite capture), ∀ (x5 : Finset ((capture → Bool) ≃ (capture → Bool))), ∀ (x6 : capture ≃ capture), @Membership.mem ((capture → Bool) ≃ (capture → Bool)) (Finset
                   ((capture → Bool) ≃ (capture → Bool))) _ (@Union.union (Finset ((capture → Bool) ≃ (capture → Bool))) (@Finset.instUnion ((capture → Bool) ≃ (capture → Bool)) (fun (a : (capture → Bool) ≃ (capture → Bool)) => fun
                   (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype (capture → Bool) (capture → Bool) (fun (x9 : capture → Bool) => fun (x10 : capture → Bool) => @Fintype.decidablePiFintype capture (fun a =>
                   Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩)) x9 x10) (@Pi.instFintype capture (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture
                   (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩)) _) a b)) x5 (@Finset.image (capture ≃ capture) ((capture → Bool) ≃ (capture → Bool)) (fun (a : (capture → Bool) ≃ (capture → Bool)) => fun
                   (b : (capture → Bool) ≃ (capture → Bool)) => @Fintype.decidableEqEquivFintype (capture → Bool) (capture → Bool) (fun (x9 : capture → Bool) => fun (x10 : capture → Bool) => @Fintype.decidablePiFintype capture (fun a =>
                   Bool) _ (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩)) x9 x10) (@Pi.instFintype capture (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture
                   (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩)) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (capture ≃ capture) (@Equiv.instFintype capture capture (fun a b => Classical.propDecidable
                   (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩)) (@Fintype.ofFinite capture (queue._proof_1 ⟨⟨⟨PUnit.unit, capture⟩, x4⟩, x5⟩))))))
                   (Equiv.arrowCongr x6 (Equiv.refl Bool)) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    let q4 := GermKit.U.standard Type
                    let q28 := Packet p.I
                    let q32 := HPerm q28
                    let q54 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty p.I
                    have q62 := Concert.finite p
                    let q63 := Transfer.Prog.push { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 } (fun (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) (Transfer.Prog.assumeProof
                      ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Finite ρ.2) (HFinite p.I) q54 q62) p.menu
                    have q70 := fun (q34 : ShelfModel.Stage) => have q68 := (fun (q35 : ShelfModel.Sample → Type) (q36 : Rep q34 p.I q35) => have q37 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp q34 _ _ _ _
                      (@Transfer.Prog.models_push q34 (PUnit.{1}) _ q4 _ _ _ q35 (@Transfer.Prog.models_empty q34) q36)) :); have q66 := (fun (q38 : Reidx q34) (q39 : ∀ (i : ShelfModel.Sample), Finite (q35 (q38.run i))) =>
                      have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q35 (q38.run i)) (@Transfer.Prog.models_empty q38.stage) (Rep.reidx q36 q38) :); have q41 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ Bit _ (fun i => Bool) q40 (@Transfer.tr_std q38.stage Type Bool) :); have q42 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                      (Packet p.I) _ (fun i => q35 (q38.run i) → Bool) (@Transfer.Prog.models_empty q38.stage) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet p.I) _ (fun i => q35
                      (q38.run i) → Bool) q43 q42 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q44 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm (Packet p.I)) _ (fun i => (q35
                      (q38.run i) → Bool) ≃ (q35 (q38.run i) → Bool)) (@Transfer.Prog.models_empty q38.stage) q45 :); have q47 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q46 :); have q65 := (fun (q48 : Reidx q38.stage)
                      (q49 : (i : ShelfModel.Sample) → Finset ((q35 (q38.run (q48.run i)) → Bool) ≃ (q35 (q38.run (q48.run i)) → Bool))) (q50 : Rep q48.stage p.menu q49) => have q52 := (fun (q51 : ShelfModel.Sample) => q39 (q48.run q51) :);
                      have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q35 (q38.run (q48.run i))) (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q36 q38) q48) :);
                      have q55 := (@Transfer.Prog.models_assumeProof q48.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q54 (Concert.finite p) (fun i => ⟨PUnit.unit, q35 (q38.run (q48.run i))⟩) q52 q53 :);
                      have q56 := (Transfer.Prog.models_push _ (fun ρ => Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ q49 q55 q50 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q35
                      (q38.run (q48.run i)) → Bool) (@Transfer.Prog.models_empty q48.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
                      (@Transfer.Prog.models_empty q48.stage) (Rep.reidx (Rep.reidx q36 q38) q48)) (@Transfer.tr_std _ Type Bool))) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q35 (q38.run
                      (q48.run i)) → Bool) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q48.stage) (Rep.reidx
                      (Rep.reidx q36 q38) q48)) (@Transfer.tr_std _ Type Bool))) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i =>
                      (q35 (q38.run (q48.run i)) → Bool) ≃ (q35 (q38.run (q48.run i)) → Bool)) (@Transfer.Prog.models_empty q48.stage) q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q60 :);
                      have q64 := (@Transfer.Prog.fits q48.stage ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun
                      (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion
                      ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun
                      (x11 : ρ.1.1.2 → Bool) => fun (x12 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x11 x12) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b =>
                      Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2) ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun
                      (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x11 : ρ.1.1.2 → Bool) => fun (x12 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a =>
                      Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x11 x12) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x
                      (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2)
                      (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) q63 (Menu p.I) (fun i => ⟨⟨⟨PUnit.unit, q35 (q38.run (q48.run i))⟩, q39 (q48.run i)⟩, q49 i⟩) q56 q61 :); (Transfer.doneBase q48.stage _ q64 :) :); (Transfer.discharge _ _
                      (Menu p.I) _ _ q47 q65 :) :); (Transfer.dischargeProof _ _ _ (Concert.finite p) _ q37 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q34 (Type 1) Type) q68 :)
                    have q77 := Transfer.doneClose _ _ q70
                    let q78 := @Transfer.Prog.read ((ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (fun ρ => Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (fun
                      (ρ : (ρ : { ρ : (_ : PUnit.{1}) × Type // Finite ρ.2 }) × Finset ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) => @Union.union (Finset ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool))) (@Finset.instUnion
                      ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun
                      (x15 : ρ.1.1.2 → Bool) => fun (x16 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a => Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x15 x16) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b =>
                      Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b)) ρ.2 (@Finset.image (ρ.1.1.2 ≃ ρ.1.1.2) ((ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) (fun (a : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => fun
                      (b : (ρ.1.1.2 → Bool) ≃ (ρ.1.1.2 → Bool)) => @Fintype.decidableEqEquivFintype (ρ.1.1.2 → Bool) (ρ.1.1.2 → Bool) (fun (x15 : ρ.1.1.2 → Bool) => fun (x16 : ρ.1.1.2 → Bool) => @Fintype.decidablePiFintype ρ.1.1.2 (fun a =>
                      Bool) _ (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) x15 x16) (@Pi.instFintype ρ.1.1.2 (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) _) a b) (fun x => Equiv.arrowCongr x
                      (Equiv.refl Bool)) (@Finset.univ (ρ.1.1.2 ≃ ρ.1.1.2) (@Equiv.instFintype ρ.1.1.2 ρ.1.1.2 (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) (@Fintype.ofFinite ρ.1.1.2 ρ.1.2)
                      (@Fintype.ofFinite ρ.1.1.2 ρ.1.2))))) q63 (Menu p.I) q77
                    have q93 := fun (q1 : ShelfModel.Stage) => have q91 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 p.I q2) => have q5 := (Transfer.tr_fact (IsHFinite p.I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
                      (@Transfer.Prog.models_push q1 (PUnit.{1}) _ q4 _ _ _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q89 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Finite (q2 (q6.run i))) =>
                      have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ Bit _ (fun i => Bool) q8 (@Transfer.tr_std q6.stage Type Bool) :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
                      (Packet p.I) _ (fun i => q2 (q6.run i) → Bool) (@Transfer.Prog.models_empty q6.stage) q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Packet p.I) _ (fun i => q2 (q6.run i) → Bool) q11 q10 :);
                      have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm (Packet p.I)) _ (fun i => (q2 (q6.run i) → Bool) ≃ (q2
                      (q6.run i) → Bool)) (@Transfer.Prog.models_empty q6.stage) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q14 :); have q88 := (fun (q16 : Reidx q6.stage)
                      (q17 : (i : ShelfModel.Sample) → Finset ((q2 (q6.run (q16.run i)) → Bool) ≃ (q2 (q6.run (q16.run i)) → Bool))) (q18 : Rep q16.stage p.menu q17) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _
                      (fun i => q2 (q6.run (q16.run i))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx q3 q6) q16) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2 (q6.run
                      (q16.run i))) q19 (Rep.reidx (Rep.reidx q3 q6) q16) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q87 := (fun (q22 : Reidx q16.stage) (q23 : (i : ShelfModel.Sample) → q2 (q6.run
                      (q16.run (q22.run i))) ≃ q2 (q6.run (q16.run (q22.run i)))) (q24 : Rep q22.stage g q23) => have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ p.I _ (fun i => q2 (q6.run (q16.run (q22.run i))))
                      (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q16) q22) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q25
                      (@Transfer.tr_std q22.stage Type Bool) :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q2 (q6.run (q16.run
                      (q22.run i))) → Bool) (@Transfer.Prog.models_empty q22.stage) q27 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q28 _ (fun i => q2 (q6.run (q16.run (q22.run i))) → Bool) q29 q27 :);
                      have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q30 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q32 _ (fun i => (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run
                      (q16.run (q22.run i))) → Bool)) (@Transfer.Prog.models_empty q22.stage) q31 :); have q72 := (fun (q71 : ShelfModel.Sample) => q7 (q16.run (q22.run q71)) :); have q73 := (Transfer.Prog.models_push _ (fun ρ =>
                      Type) q4 _ p.I _ (fun i => q2 (q6.run (q16.run (q22.run i)))) (@Transfer.Prog.models_empty q22.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q16) q22) :); have q74 := (@Transfer.Prog.models_assumeProof q22.stage
                      ((_ : PUnit.{1}) × Type) (fun ρ => Finite ρ.2) _ q54 q62 (fun i => ⟨PUnit.unit, q2 (q6.run (q16.run (q22.run i)))⟩) q72 q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Finset
                      ((ρ.1.2 → Bool) ≃ (ρ.1.2 → Bool))) (Menu p.I) _ p.menu _ (fun i => q17 (q22.run i)) q74 (@Rep.reidx _ _ _ p.menu q17 q18 q22) :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q75 :);
                      have q79 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) (HFinset q32) _ q78 _ (fun (i : ShelfModel.Sample) => @Union.union (Finset ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool))) (@Finset.instUnion ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) (fun (a : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) => fun (b : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) => @Fintype.decidableEqEquivFintype (q2 (q6.run (q16.run (q22.run i))) → Bool) (q2 (q6.run
                      (q16.run (q22.run i))) → Bool) (fun (x51 : q2 (q6.run (q16.run (q22.run i))) → Bool) => fun (x52 : q2 (q6.run (q16.run (q22.run i))) → Bool) => @Fintype.decidablePiFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a =>
                      Bool) _ (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) x51 x52) (@Pi.instFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run
                      (q16.run (q22.run i))))) _) a b)) (q17 (q22.run i)) (@Finset.image (q2 (q6.run (q16.run (q22.run i))) ≃ q2 (q6.run (q16.run (q22.run i)))) ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) (fun (a : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) => fun (b : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) => @Fintype.decidableEqEquivFintype (q2 (q6.run (q16.run (q22.run i))) → Bool) (q2 (q6.run (q16.run (q22.run i))) → Bool) (fun (x51 : q2 (q6.run (q16.run (q22.run i))) → Bool) => fun (x52 : q2
                      (q6.run (q16.run (q22.run i))) → Bool) => @Fintype.decidablePiFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a => Bool) _ (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) x51 x52) (@Pi.instFintype (q2 (q6.run
                      (q16.run (q22.run i)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (q2
                      (q6.run (q16.run (q22.run i))) ≃ q2 (q6.run (q16.run (q22.run i)))) (@Equiv.instFintype (q2 (q6.run (q16.run (q22.run i)))) (q2 (q6.run (q16.run (q22.run i)))) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
                      Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))))))) q33 q76 :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _
                      (@sew._proof_1 p.I g) _ (@Transfer.Prog.models_push _ _ _ _ _ g _ q23 q25 q24) :); have q81 := (@Transfer.Prog.models_push q22.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q32 (Transfer.Prog.push
                      ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q32) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q32) q78) (sew g) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : PUnit.{1}) × Type)
                      (fun ρ => Finset ρ.2) (⟨PUnit.unit, (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)⟩) (@Union.union (Finset ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool))) (@Finset.instUnion ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) (fun (a : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) => fun (b : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) => @Fintype.decidableEqEquivFintype (q2 (q6.run (q16.run (q22.run i))) → Bool) (q2 (q6.run
                      (q16.run (q22.run i))) → Bool) (fun (x53 : q2 (q6.run (q16.run (q22.run i))) → Bool) => fun (x54 : q2 (q6.run (q16.run (q22.run i))) → Bool) => @Fintype.decidablePiFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a =>
                      Bool) _ (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) x53 x54) (@Pi.instFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run
                      (q16.run (q22.run i))))) _) a b)) (q17 (q22.run i)) (@Finset.image (q2 (q6.run (q16.run (q22.run i))) ≃ q2 (q6.run (q16.run (q22.run i)))) ((q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) (fun (a : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run (q22.run i))) → Bool)) => fun (b : (q2 (q6.run (q16.run (q22.run i))) → Bool) ≃ (q2 (q6.run (q16.run
                      (q22.run i))) → Bool)) => @Fintype.decidableEqEquivFintype (q2 (q6.run (q16.run (q22.run i))) → Bool) (q2 (q6.run (q16.run (q22.run i))) → Bool) (fun (x53 : q2 (q6.run (q16.run (q22.run i))) → Bool) => fun (x54 : q2
                      (q6.run (q16.run (q22.run i))) → Bool) => @Fintype.decidablePiFintype (q2 (q6.run (q16.run (q22.run i)))) (fun a => Bool) _ (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) x53 x54) (@Pi.instFintype (q2 (q6.run
                      (q16.run (q22.run i)))) (fun a => Bool) (fun a b => Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) _) a b) (fun x => Equiv.arrowCongr x (Equiv.refl Bool)) (@Finset.univ (q2
                      (q6.run (q16.run (q22.run i))) ≃ q2 (q6.run (q16.run (q22.run i)))) (@Equiv.instFintype (q2 (q6.run (q16.run (q22.run i)))) (q2 (q6.run (q16.run (q22.run i)))) (fun a b => Classical.propDecidable (a = b)) (fun a b =>
                      Classical.propDecidable (a = b)) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i))))) (Fintype.ofFinite (q2 (q6.run (q16.run (q22.run i)))))))))) (fun i => Equiv.arrowCongr (q23 i) (Equiv.refl Bool)) q79 q80 :);
                      have q82 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q81 :); have q85 := (fun (q83 : ShelfModel.Sample) => q0 _ (q7 (q16.run (q22.run q83))) (q17 (q22.run q83)) (q23 q83) :);
                      (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q82 q85) :) :); (Transfer.discharge _ _ (HPerm p.I) _ _ q21 q87 :) :); (Transfer.discharge _ _ (Menu p.I) _ _ q15 q88 :) :); (Transfer.dischargeProof _ _ _ (id
                      (Concert.finite p)) _ q5 q89 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q91 :)
                    exact Transfer.doneClose _ _ q93); clear g; intro capture capture capture g)
  simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and]
  exact .inr ⟨g,rfl⟩

theorem id_queue : (1 : HPerm (Packet p.I)) ∈ queue p := by
  have e : sew (1 : HPerm p.I) = 1 := by (suffices q0 : ∀ (capture : Type), Equiv.arrowCongr (Equiv.refl capture) (Equiv.refl Bool) = Equiv.refl (capture → Bool) from (by
                                             set_option backward.isDefEq.respectTransparency false in
                                             have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 p.I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                               (GermKit.U.standard Type) _ p.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 p.I) _ q4 :);
                                               have q6 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 ≃ ρ.2) (HPerm p.I) _ 1 _ (fun i => Equiv.refl (q2 i)) q4 q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 p.I 1) _ q6 :);
                                               have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (Packet p.I) _ (fun i => q2 i → Bool) (@Transfer.Prog.models_empty q1)
                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ q4 (@Transfer.tr_std q1 Type Bool))) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _
                                               (@instOneElHPerm._proof_1 (Packet p.I)) _ q8 :); have q11 := (Transfer.finish _ _ (Transfer.tr_eq _ _ (sew 1) _ _ _ q7 q9) (fun (q10 : ShelfModel.Sample) => q0 (q2 q10)) :);
                                               (Transfer.doneBase q1 _ q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q12 :)
                                             exact Transfer.doneClose _ _ q14); intro capture); rfl
  rw [← e]; exact sew_queue _

scoped instance : Testable (Queue p) := by
  apply test_of_exp _ (hlog (HFinset.card p.menu + 1) + hcard p.I * (hcard p.I:ℝˢ))
  · refine (show (hcard (Queue p) : ℝˢ) ≤
        ((HFinset.card p.menu + (hcard p.I)^(hcard p.I) : ℕˢ) : ℝˢ) from
        by exact_mod_cast queue_card).trans ?_
    suffices s : ∀ a n : ℕˢ, ((a+n^n : ℕˢ) : ℝˢ) ≤ hexp (hlog (a+1) + n*(n:ℝˢ)) from s _ _
    (suffices q0 : ∀ (a n : ℕ), Nat.cast (a + n ^ n) ≤ Real.exp (Real.log (Nat.cast a + 1) + Nat.cast n * Nat.cast n) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q42 : (∀ (q1 : NSA.Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ), Rep q2.stage (α := fun (i : ShelfModel.Sample) => ℕ) q1 q3 → Transfer.Tr q2.stage (∀ (x : NSA.Obj.El (fixed ℕ)), hnatCast
          (q1 + x ^ x) ≤ hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast x) (hnatCast x))) fun (i : ShelfModel.Sample) => ∀ (y : ℕ), Nat.cast (q3 i + y ^ y) ≤ Real.exp (Real.log (Nat.cast
          (q3 i) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast y) (Nat.cast y)) :) := fun (q1 : NSA.Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage (α := fun
          (i : ShelfModel.Sample) => ℕ) q1 q3) => have q22 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => Real.log ρ.2) (Transfer.Prog.push PUnit.{1} (fun
                                                    (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q1 + OfNat.ofNat (nat_lit 1))) (fixed ℝ)) := (hlog._proof_1 (hnatCast q1 + OfNat.ofNat (nat_lit 1)) :);
          have q23 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HAdd.hAdd (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q1)) (OfNat.ofNat (nat_lit 1))) (fixed ℝ)) := (@instAddHy._proof_1 ℝ Real.instAdd
          (hnatCast q1) (OfNat.ofNat (nat_lit 1)) :); have q24 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun
                                                        (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q1) (fixed ℝ)) := (@hnatCast._proof_1 ℝ Real.instNatCast q1 :);
          have q40 : (∀ (q5 : NSA.Obj.El (fixed ℕ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℕ), Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℕ) q5 q7 → Transfer.Tr q6.stage (Transfer.Prog.readProp
            ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ).snd (β := fun (x : PUnit.{1}) => ℝ) ≤ ρ.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ))
            (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast (q1 + q5 ^ q5))) (hexp (hlog
            (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5))))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℝ) (Sigma.fst (β := fun
            (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i))) (Real.exp (Real.log (Nat.cast (q3
            (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i)))))) : ℝ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i))) (Real.exp (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i))))) : ℝ) :) := (fun
          (q5 : NSA.Obj.El (fixed ℕ)) (q6 : Reidx q2.stage) (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℕ) q5 q7) =>
          have q9 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty
            (q1 + q5 ^ q5)) (fixed ℝ) :) := (@hnatCast._proof_1 ℝ Real.instNatCast (q1 + q5 ^ q5 :) :);
          have q10 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q1) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) () (q3 (q6.run i))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q1 _ (fun (i : ShelfModel.Sample) => q3 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q4 q6) :);
          have q11 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q5) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) =>
            ℕ) () (q7 i)) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ q5 _ q7 (@Transfer.Prog.models_empty q6.stage) q8 :);
          have q12 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q5) q5) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q7 i)) (q7 i)) := (Transfer.Prog.models_push _ (fun
          (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ q5 _ q7 q11 q8 :); have q13 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow
                                                                           (α := ℕ) (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun
                                                                           (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q5) q5) (fixed ℕ)) := (@instPowHy._proof_1 ℕ ℕ NPow.toPow q5 q5 :);
          have q14 : (Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HPow.hPow (α := ℕ)
            (β := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q5) q5) (fixed ℕ) q13) fun
            (i : ShelfModel.Sample) => HPow.hPow (α := ℕ) (β := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q7 i)) (q7 i)).1.2 (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ)
            (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q7 i)) (q7 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q5 q5) _ q12 :);
          have q15 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℕ) × ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
            (fixed ℕ) Transfer.Prog.empty q1) (q5 ^ q5)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q3 (q6.run i)))
            (q7 i ^ q7 i) :) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) _ (q5 ^ q5 :) _ (fun (i : ShelfModel.Sample) => q7 i ^ q7 i :) q10 q14 :);
          have q16 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HAdd.hAdd (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q1) (q5 ^ q5)) (fixed ℕ) :) := (@instAddHy._proof_1 ℕ instAddNat q1 (q5 ^ q5 :) :);
          have q17 : (Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℕ) (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => ℕ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℕ) × ℕ) => HAdd.hAdd
            (α := ℕ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q1) (q5 ^ q5)) (fixed ℕ) q16)
            fun (i : ShelfModel.Sample) => HAdd.hAdd (α := ℕ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q3 (q6.run i))) (q7 i ^ q7 i)).1.2 (Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℕ) => ℕ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q3 (q6.run i))) (q7 i ^ q7 i)).2 :) := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℕ instAddNat q1 (q5 ^ q5 :)) _ q15 :);
          have q18 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℕ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty (q1 + q5 ^ q5)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : PUnit.{1}) => ℕ) () (q3 (q6.run i) + q7 i ^ q7 i) :) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℕ) (fixed ℕ) _ (q1 + q5 ^ q5 :) _ (fun (i : ShelfModel.Sample) => q3 (q6.run i) + q7 i ^ q7 i :)
          (@Transfer.Prog.models_empty q6.stage) q17 :); have q19 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast (q1 + q5 ^ q5)))
                                                           fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i)) :) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ)
          (fixed ℝ) _ ((hnatCast (q1 + q5 ^ q5) : (Hy ℝ)) :) _ ((fun (i : ShelfModel.Sample) => Nat.cast (q3 (q6.run i) + q7 i ^ q7 i) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q6.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q9 _ q18) :); have q20 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => Real.exp ρ.2) (Transfer.Prog.push PUnit.{1} (fun
                                                            (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5))) (fixed ℝ)) := (hexp._proof_1
          (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5)) :);
          have q21 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HAdd.hAdd (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)))) (HMul.hMul (α := Hy ℝ) (hnatCast q5)
            (hnatCast q5))) (fixed ℝ)) := (@instAddHy._proof_1 ℝ Real.instAdd (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1))) (HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5)) :);
          have q25 : (Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q1) (fixed ℝ) q24) fun (i : ShelfModel.Sample) => Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q3 (q6.run i))).2) := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q1) _ q10 :); have q26 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q1)) fun
                                                                 (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _
          (hnatCast q1) _ (fun (i : ShelfModel.Sample) => Nat.cast (q3 (q6.run i))) (@Transfer.Prog.models_empty q6.stage) q25 :); have q27 : (@Rep q6.stage (fixed ℝ) (fun x => ℝ) (std 1) (fun x => 1)) := (@Transfer.tr_std q6.stage ℝ
          (OfNat.ofNat (nat_lit 1)) :); have q28 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ)
                                          (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q1)) (OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
                                          (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i)))) (OfNat.ofNat (nat_lit 1))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) =>
          ℝ) (fixed ℝ) _ (OfNat.ofNat (nat_lit 1)) _ (fun (i : ShelfModel.Sample) => OfNat.ofNat (nat_lit 1)) q26 q27 :);
          have q29 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q1 + OfNat.ofNat (nat_lit 1))) fun (i : ShelfModel.Sample) =>
            Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (hnatCast q1 + OfNat.ofNat (nat_lit 1)) _ (fun
          (i : ShelfModel.Sample) => Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q28) :);
          have q30 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)))) fun
            (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (hlog
          (hnatCast q1 + OfNat.ofNat (nat_lit 1))) _ (fun (i : ShelfModel.Sample) => Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q22 _ q29) :);
          have q31 : (Transfer.Prog.Fits ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q5)) (hnatCast q5)) (fixed ℝ)) := (@instMulHy._proof_1 ℝ Real.instMul (hnatCast q5)
          (hnatCast q5) :); have q32 : (Transfer.Prog.Fits ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℕ)
                              (fixed ℕ) Transfer.Prog.empty q5) (fixed ℝ)) := (@hnatCast._proof_1 ℝ Real.instNatCast q5 :);
          have q33 : (Rep q6.stage (α := fun (i : ShelfModel.Sample) => ℝ) (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => ℝ) (fun (ρ : (_ : PUnit.{1}) × ℕ) => Nat.cast ρ.2) (Transfer.Prog.push PUnit.{1} (fun
            (ρ : PUnit.{1}) => ℕ) (fixed ℕ) Transfer.Prog.empty q5) (fixed ℝ) q32) fun (i : ShelfModel.Sample) => Nat.cast (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℕ) () (q7 i)).2) := (Transfer.Prog.rep_read _ _ _ _ _
          (@hnatCast._proof_1 ℝ Real.instNatCast q5) _ q11 :); have q34 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast q5)) fun
                                                                 (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q7 i))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _
          (hnatCast q5) _ (fun (i : ShelfModel.Sample) => Nat.cast (q7 i)) (@Transfer.Prog.models_empty q6.stage) q33 :);
          have q35 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (hnatCast q5)) (hnatCast q5)) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q7 i))) (Nat.cast
            (q7 i))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (hnatCast q5) _ (fun (i : ShelfModel.Sample) => Nat.cast (q7 i)) q34 q33 :);
          have q36 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)))) (HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℝ) () (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)))) (HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i)))) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ)
          (fixed ℝ) _ (HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5)) _ (fun (i : ShelfModel.Sample) => HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i))) q30 (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q35) :);
          have q37 : (Transfer.Prog.Models q6.stage (Γ := (_ : PUnit.{1}) × ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ)
            (hnatCast q5) (hnatCast q5))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast
            (q7 i)))) := (Transfer.Prog.models_push _ (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) _ (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5)) _ (fun (i : ShelfModel.Sample) => Real.log
          (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i))) (@Transfer.Prog.models_empty q6.stage) (Transfer.Prog.rep_read _ _ _ _ _ q21 _ q36) :);
          have q38 : (Transfer.Prog.Models q6.stage (Γ := (_ : (_ : PUnit.{1}) × ℝ) × ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ)
            (fixed ℝ) Transfer.Prog.empty (hnatCast (q1 + q5 ^ q5))) (hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5)))) fun (i : ShelfModel.Sample) => Sigma.mk (β := fun
            (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i))) (Real.exp (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast
            (q7 i)) (Nat.cast (q7 i)))) :) := (Transfer.Prog.models_push _ (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) _ (hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5))) _ (fun
          (i : ShelfModel.Sample) => Real.exp (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i)))) q19 (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q37) :);
          have q39 : (Transfer.Tr q6.stage (Transfer.Prog.readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.fst (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ).snd (β := fun (x : PUnit.{1}) => ℝ) ≤ ρ.snd
            (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℝ) (fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (fixed ℝ) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => ℝ) (fixed ℝ) Transfer.Prog.empty (hnatCast
            (q1 + q5 ^ q5))) (hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast q5) (hnatCast q5))))) fun (i : ShelfModel.Sample) => LE.le (α := ℝ) (Sigma.snd (β := fun (x : PUnit.{1}) => ℝ) (Sigma.fst
            (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i))) (Real.exp (Real.log (Nat.cast (q3
            (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast (q7 i)))))) : ℝ) (Sigma.snd (β := fun (x : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk (β := fun (ρ : (_ : PUnit.{1}) × ℝ) => ℝ) (Sigma.mk
            (β := fun (ρ : PUnit.{1}) => ℝ) () (Nat.cast (q3 (q6.run i) + q7 i ^ q7 i))) (Real.exp (Real.log (Nat.cast (q3 (q6.run i)) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast (q7 i)) (Nat.cast
            (q7 i))))) : ℝ) :) := (Transfer.Prog.tr_readProp _ (fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => LE.le (α := ℝ) ρ.1.2 ρ.2) _ _ q38 :); (q39 :) :);
          have q41 : (Transfer.Tr q2.stage (∀ (x : NSA.Obj.El (fixed ℕ)), hnatCast (q1 + x ^ x) ≤ hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast x) (hnatCast x))) fun (i : ShelfModel.Sample) =>
            ∀ (y : ℕ), Nat.cast (q3 i + y ^ y) ≤ Real.exp (Real.log (Nat.cast (q3 i) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast y) (Nat.cast y)) :) := (Transfer.tr_all _ _ (fun (n : NSA.Obj.El (fixed ℕ)) => hnatCast
          (q1 + n ^ n) ≤ hexp (hlog (hnatCast q1 + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast n) (hnatCast n)) :) (fun (i : ShelfModel.Sample) (n : ℕ) => Nat.cast (q3 i + n ^ n) ≤ Real.exp (Real.log (Nat.cast
          (q3 i) + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)) :) (@Transfer.tr_std q2.stage Type ℕ) q40 :); (q41 :)
        have q43 : (Transfer.Tr ShelfModel.Stage.first (∀ (x n : NSA.Obj.El (fixed ℕ)), hnatCast (x + n ^ n) ≤ hexp (hlog (hnatCast x + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast n) (hnatCast n))) fun
          (i : ShelfModel.Sample) => ∀ (y n : ℕ), Nat.cast (y + n ^ n) ≤ Real.exp (Real.log (Nat.cast y + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)) :) := Transfer.tr_all _ _ (fun (a : NSA.Obj.El (fixed ℕ)) =>
          ∀ (n : NSA.Obj.El (fixed ℕ)), hnatCast (a + n ^ n) ≤ hexp (hlog (hnatCast a + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast n) (hnatCast n)) :) (fun (i : ShelfModel.Sample) (a : ℕ) => ∀ (n : ℕ), Nat.cast
          (a + n ^ n) ≤ Real.exp (Real.log (Nat.cast a + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := ℝ) (Nat.cast n) (Nat.cast n)) :) (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q42
        have q45 : (∀ (x n : NSA.Obj.El (fixed ℕ)), hnatCast (x + n ^ n) ≤ hexp (hlog (hnatCast x + OfNat.ofNat (nat_lit 1)) + HMul.hMul (α := Hy ℝ) (hnatCast n) (hnatCast n)) :) := Transfer.finish _ _ q43 (fun (q44 : ShelfModel.Sample) =>
          q0)
        exact q45))
    intro a n
    rw [Real.exp_add, Real.exp_log (by positivity)]
    push_cast
    have l := Real.add_one_le_exp ((n:ℝ)*n)
    have t : (n:ℝ)^n ≤ Real.exp ((n:ℝ)*n) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) ((le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp _)) _
    rw [add_mul,one_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (by nlinarith)) t
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := hlog (hnatCast (HFinset.card p.menu) + 1)
     let q3 : (Hy ℝ) := hnatCast (hcard p.I) * hnatCast (hcard p.I)
     let q4 := q2 + q3
     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
     let q8 := Q 502900000
     let q9 := Tropic.Step.zero q7
     have q11 := fun (q5 : Tropic.Good q7 false false q8) => @Iff.mp (0 < q8) (¬Tropic.Good q7 true true q8) (Tropic.Op.ltNot q7 q9 q8) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q8 true q5)
     let q12 := Tropic.Step.one q7
     have q13 := Tropic.Step.cmp_link q7 (Scale.v precision) q8 q12 (@And.right _ _ (@QS_cmp _)) q11
     let q14 := Tropic.Step.cost q7 (Scale.v precision)
     let q15 := Slack 600000000
     have q16 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q17 : (Tropic.Basis q7) := { base := 13, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q14) (Tropic.fork q7 1 (fun h => q12) fun h => Scale.v precision)) (Tropic.fork q7 3 (fun h => Q 509999999)
                                        (Tropic.fork q7 4 (fun h => Tropic.Step.cost q7 (Q 509999999)) fun h => q15))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q4) (Tropic.fork q7 7 (fun h => hnatCast (hcard p.I)) fun h => q3))
       (Tropic.fork q7 9 (fun h => q2) (Tropic.fork q7 10 (fun h => 2) fun h => Tropic.Op.sub q7 2 (Scale.v precision)))) }
     have q18 := Tropic.spot_intro q7 q17 4 (Tropic.Step.cost q7 (Q 509999999)) 13 rfl rfl
     let q19 := Tropic.Mag.join q7 (Tropic.Mag.join q7 q8 (Q 509999999)) (Scale.v receipt)
     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q7 q19)
     have q21 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q20)
     have q22 := Tropic.spot_intro q7 q17 3 (Q 509999999) 13 rfl rfl
     have q23 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 509999999 rfl
     have q24 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Q 509999999) q12) (@Iff.refl _) (Q_gap q23)
     let q25 := Tropic.Step.two q7
     have q26 := Tropic.Mag.weak _ _ _ q25 _ _ q22 _ _ q18 (Tropic.Step.cost_lb q7 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.twoMark q7 q19)
     have q27 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 1 q12 13 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q26)
     have q28 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))))) 13 rfl rfl
     have q29 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _ q22 q24 q13 _ q27 q28
     have q30 := @Iff.mp _ (¬Tropic.Cmp q7 (Q 509999999) q15 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
     have q33 := fun (q31 : Tropic.Good q7 false false q15) => @Iff.mp (0 < q15) (¬Tropic.Good q7 true true q15) (Tropic.Op.ltNot q7 q9 q15) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q7 q15 true q31)
     have q34 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 5 q15 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (@tall _ instBigReceipt) q33 (@Tropic.Mag.rightMark q7 q19 _ _ (Tropic.Mag.rootMark q7 q19))
     have q35 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 5 q15 13 rfl rfl) q30 q13 _ q34 (@Tropic.checked q7 q17 _ 13 rfl rfl)
     have q36 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl)
     have q37 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q36)
     have q38 := Tropic.spot_intro q7 q17 7 (hnatCast (hcard p.I)) 13 rfl rfl
     have q40 := Tropic.Lin.ofZero _ _ false q4 _ (@Tropic.Lin.rzNeg q7 q17 _ (@Tropic.Lin.radd q7 q17 q2 _ (@Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) q3 _ (Tropic.spot_intro q7 q17 8 q3 13 rfl rfl) q4 _
       (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) rfl))
     have q43 := Tropic.spot_intro q7 q17 2 (Scale.v precision) 13 rfl rfl
     have q45 := Tropic.Mag.ofUnit _ _ (Scale.v receipt) _ (Tropic.Mag.negUnit _ _ _ q36)
     have q48 := fun (q46 : Tropic.Good q7 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q46)
     have q57 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzPlus q7 q17 _ (@Tropic.Lin.rscale q7 q17 _ _ (@Tropic.spot_intro q7 q17 10 _ 13 rfl rfl) q12 _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) 1 2 (@Tropic.Op.castRow q7 2)) _
       (@Tropic.Lin.radd q7 q17 _ _ (@Tropic.spot_intro q7 q17 11 _ 13 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro q7 q17 10 _ 13 rfl rfl) (@Tropic.Op.subRow q7 _ _)))
     have q58 := Tropic.spot_intro q7 q17 11 (Tropic.Op.sub q7 2 (Scale.v precision)) 13 rfl rfl
     have q59 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 2 (Scale.v precision))) (Tropic.Op.leSub q7 2 (Scale.v precision)) (Scale.two_le (QS 502900000))
     have q62 := fun (q56 : ¬Tropic.Promo q7 true q12 (Scale.v precision)) => have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q56) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 11))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q58 q59) :); (Tropic.Lin.finish q7 q17 true q12 true (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.spot (Nat.pow 13 2)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 13 11))))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 1 (@Tropic.checked q7 q17 _ 13 rfl rfl) (Tropic.Step.pos_one q7) :)
     have q63 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
     have q64 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q25 _ _ q63 q13) (Tropic.Mag.leftMark _ _ _ _ q20)
     have q99 := fun (q1 : ¬Scale.Mod receipt q4) => have q71 := (fun (q41 : Tropic.Cmp q7 q25 q4 q2) => have q42 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1) :);
       have q52 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) q41 (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1) (Tropic.Mag.twoMark q7 (Scale.v receipt)) :);
       have q54 := (fun (q44 : Tropic.Cmp q7 q25 q14 q12) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) q44 q48 (Tropic.Mag.twoMark q7
       (Scale.v receipt)) :); have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49) (@Tropic.checked q7 q17 _ 13 rfl rfl) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (Concert.bound p) q42 q50 :); have q53 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q51 _ q52) (@Tropic.checked q7 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q53 :) :); have q55 := (Tropic.Mag.weak _ _ _ q25 _ _
       (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ _ q43 (Tropic.Step.cost_ub _ _ q54) q48 (Tropic.Mag.twoMark q7 q19) :); have q65 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q55 _ q64) :);
       have q66 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ q65 (@Tropic.checked q7 q17 _ 13 rfl rfl) :); have q67 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (Concert.bound p) q42 q66 :); have q68 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) q41 (Tropic.Step.cmp_z q7
       (Scale.v receipt) q4 q12 q1) (Tropic.Mag.twoMark q7 q19) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) q1 q13 _
       (Tropic.Mag.plus _ _ _ _ q67 _ q68) (@Tropic.checked q7 q17 _ 13 rfl rfl) :); have q70 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q69 :); (Tropic.Mag.finish _ _ q70 :) :);
       have q72 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q17 9 q2 13 rfl rfl) q71 :); have q76 := (fun (q39 : ¬Tropic.Cmp q7 q25 q4 q3) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _
       (Tropic.spot_intro q7 q17 8 q3 13 rfl rfl) q39 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 9)) q72 (Tropic.Pack.spot (Nat.pow 13 8)) q73 :); (Tropic.Lin.finish q7 q17 false q4 false (Tropic.Pack.spot
       (Nat.pow 13 6)) (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 8)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q74) 0 (@Tropic.checked q7 q17 _ 13 rfl rfl) (Tropic.Step.cmp_z q7
       (Scale.v receipt) q4 q12 q1) :) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1) :); have q78 := (Tropic.Mag.ofMul _ _ _ _ q38 _ _ q38 _ _
       (Tropic.spot_intro q7 q17 8 q3 13 rfl rfl) rfl q77 :); have q79 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.ofUnit _ _ q19 _ q78) :); have q83 := (fun (q80 : Tropic.Good q7 false false (hnatCast (hcard p.I))) =>
       have q81 := (Tropic.Step.prod_left q7 (hnatCast (hcard p.I)) (hnatCast (hcard p.I)) q3 rfl q80 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1) q81 :) :);
       have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 8 q3 13 rfl rfl) (Classical.byContradiction q76) (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1)
       (Tropic.Mag.twoMark q7 (Scale.v receipt)) :); have q90 := (fun (q84 : Tropic.Cmp q7 q25 q14 q12) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (Concert.size p) q83
       (@Tropic.Mag.forceMark q7 q17 _ _ _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ (@Tropic.Mag.plus q7 q17 _ _ q45 _ (@Tropic.Mag.weak q7 q17 _ q25 q14 _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) q12 _
       (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) q84 q48 (Tropic.Mag.twoMark q7 (Scale.v receipt)))) (@Tropic.checked q7 q17 _ 13 rfl rfl)) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 2) _ q86 :);
       have q88 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q7 q17 _ _ q45 _ (@Tropic.Mag.ofUnit q7 q17 _ _ q78)) _ q87 :); have q89 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) q1 q13 _ q88 (@Tropic.checked q7 q17 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q89 :) :); have q91 := (Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ _ q43
       (Tropic.Step.cost_ub _ _ q90) q48 (Tropic.Mag.twoMark q7 q19) :); have q92 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q91 _ q64) :); have q93 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q7 q17 0 q14 13 rfl rfl) _ q92 (@Tropic.checked q7 q17 _ 13 rfl rfl) :); have q94 := (Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) (Concert.size p) q83 q93 :);
       have q95 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) _ _ (Tropic.spot_intro q7 q17 8 q3 13 rfl rfl) (Classical.byContradiction q76) (Tropic.Step.cmp_z q7 (Scale.v receipt) q4 q12 q1)
       (Tropic.Mag.twoMark q7 q19) :); have q96 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q94 2) _ q95 :); have q97 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q12 13 rfl rfl) _ _
       (Tropic.spot_intro q7 q17 6 q4 13 rfl rfl) q1 q13 _ (Tropic.Mag.plus _ _ _ _ q79 _ q96) (@Tropic.checked q7 q17 _ 13 rfl rfl) :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q29 q35) q97 :);
       (Tropic.Mag.finish _ _ q98 :)
     exact Classical.byContradiction q99)

scoped instance : Nonempty (Queue p) :=
  ⟨isub _ (HFinset.mem_pred.mpr id_queue)⟩

/-- Index for max: (kind/shift, packet perm), temperature pair. -/
abbrev Trial (p : Concert) := ((Bit ×ᵢ Key) ×ᵢ Queue p) ×ᵢ (Pad p ×ᵢ Pad p)

variable {I : NSA.Obj.{0}} [HFinite I]

/-- Tests:
* `off`: tail-square identity with no permutation.
* else: covariance under bit permutation, or either menu invariance. -/
def permitted (menu : Menu I) (b : Bit) (g : HPerm (Packet I)) (v w : Temp I) : Prop :=
  (b = off ∧ g = 1) ∨
    b ≠ off ∧ (
      (∃ f, g = sew f ∧ v = spin f w) ∨
      (g ∈ menu ∧ v = w ∧ ∃ s,
        (v = indicator s ∧ Preserves g s) ∨
        (v = indicator s (-1) ∧ Preserves g (oppSet s))))

open Classical in
/-- Target normalized statistic (normal or zero). -/
def ideal (b : Bit) (a : Key) (v w : Pad p) : ℝˢ :=
  if b = off then Normal.htail (sigma (play v) (play w)) (note a) ^ 2 else 0

theorem legal_ideal : Legal (@ideal p) := by unfold ideal; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_ite (Plot.app (Plot.app (Plot.app
                                               (legal_internal_eq J_3) (legal_auto Bit J_3)) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                               (plot_id J_3)))))) (legal_auto off J_3)) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2 ^ 2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => Normal.tail ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ)) (fun ρ => ℝ) (fun ρ => √(Real.log 2 * ∑'
  (i : ρ.1.1.2), (ρ.1.2 i - ρ.2 i) ^ 2)) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 → ℝ) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty p.I) J_3) (plot_opack (legal_auto p.I J_3) (legal_auto (fixed ℝ) J_3) (plot_fun fun J r x a => Transfer.Prog.plot_read
  ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J)
  (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ)
  (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J)
  (legal_auto p.I J)) (legal_auto Key J)) (Plot.app (Plot.asLegal a_2 J) (Plot.app (legal_ieval_const r_2 J) (Plot.app (legal_ieval_const r J) (plot_id J))))) a)))))) (legal_auto step J))))))) (plot_opack (legal_auto p.I J_3) (legal_auto
  (fixed ℝ) J_3) (plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto
  (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2)
                                                        (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                           ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read
                                                           ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                           (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J) (Plot.app (Plot.app (Plot.app (Plot.app (legal_ieval J) (legal_auto p.I J))
                                                           (legal_auto Key J)) (Plot.app (Plot.asLegal a_3 J) (Plot.app (legal_ieval_const r J) (plot_id J)))) a))))))
                                                           (legal_auto step J))))))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_3) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))))) (legal_auto step J_3))))))))) (legal_auto 0 J_3)

theorem ideal_mod (b a) (v w : Pad p) :
    accuracy.Mod (ideal b a v w) := by
  have h := Sigma.mild (by (set_option backward.isDefEq.respectTransparency false in
                            have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                            let q5 := Q 502900000
                            have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _))
                              (Tropic.Step.of_zero q4 q5 true q2)
                            let q8 := Scale.v precision
                            let q9 := Tropic.Step.one q4
                            have q10 := Tropic.Step.cmp_link q4 q8 q5 q9 (@And.right _ _ (@QS_cmp _)) q7
                            let q12 := Tropic.Step.cost q4 q8
                            have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q14 := Tropic.Op.sub q4 2 q8
                            let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q9) fun h => q8)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => hnatCast
                              (hcard p.I)) fun h => Q 503000000) (Tropic.fork q4 5 (fun h => 2) fun h => q14)) }
                            have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl)
                            let q17 := Tropic.Mag.join q4 (Scale.v accuracy) q5
                            have q18 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q16)
                            let q20 := Tropic.Step.two q4
                            have q21 := Tropic.spot_intro q4 q15 3 (hnatCast (hcard p.I)) 11 rfl rfl
                            have q22 := Tropic.Mag.ofUnit _ _ (Scale.v accuracy) _ (Tropic.Mag.negUnit _ _ _ q16)
                            have q25 := fun (q23 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q23)
                            have q33 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 5 _ 11 rfl rfl) q9 _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) 1 2
                              (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q15 q14 _ (@Tropic.spot_intro q4 q15 6 q14 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 2 q8 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 5 _ 11 rfl rfl)
                              (@Tropic.Op.subRow q4 _ q8)))
                            have q35 := @Iff.mp _ (Tropic.Good q4 true true q14) (Tropic.Op.leSub q4 2 q8) (Scale.two_le (QS 502900000))
                            have q36 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q4 q15 6 q14 11 rfl rfl) q35
                            have q39 := fun (q32 : ¬Tropic.Promo q4 true q9 q8) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q8 11 rfl rfl) q32 :); have q37 := (Tropic.Lin.plus q4 q15 true q9
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))) q36 :);
                              (Tropic.Lin.finish q4 q15 true q9 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                 (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6)))))
                                 (Tropic.Lin.plus _ _ _ _ _ q33 _ q37) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                            have q40 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q39)
                            have q41 := Tropic.Mag.rightMark q4 q17 (Scale.v accuracy) q5 (Tropic.Mag.rootMark q4 q17)
                            have q42 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 2 q8 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (And.left (QS_cmp 502900000)) (Tropic.Step.cmp_link _ q20 _ _ q40 q10) q41
                            have q46 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                            have q48 := Tropic.spot_intro q4 q15 4 (Q 503000000) 11 rfl rfl
                            have q49 := @Nat.le_of_ble_eq_true (Nat.succ 502900000) 503000000 rfl
                            have q50 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 503000000) q9) (@Iff.refl _) (Q_gap q49)
                            have q51 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q17)
                            have q52 := Tropic.Mag.weak _ _ _ _ _ _ q48 _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q50) q51
                            have q53 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) 11 rfl rfl
                            have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ q48 q50 q10 _ q52 q53
                            have q56 := fun (q1 : ¬Scale.Mod accuracy (hnatCast (hcard p.I))) => have q11 := (Tropic.Step.cmp_z q4 (Scale.v accuracy) (hnatCast (hcard p.I)) q9 q1 :); have q30 := (fun (q19 : Tropic.Cmp q4 q20 q12 q9) =>
                              have q26 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) q19 q25 (Tropic.Mag.twoMark q4 (Scale.v accuracy)) :);
                              have q27 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q22 _ q26) (@Tropic.checked q4 q15 _ 11 rfl rfl) :);
                              have q28 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (Concert.size p) q11 q27 :); have q29 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ q21 q1 q10 _ q28 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q29 :) :); have q31 := (Tropic.Mag.weak q4 q15 q17 q20 q12 (Tropic.Pack.spot
                              (Nat.pow 11 0)) (Tropic.spot_intro q4 q15 0 q12 11 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q15 2 q8 11 rfl rfl) (Tropic.Step.cost_ub _ _ q30) q25 (Tropic.Mag.twoMark q4 q17) :);
                              have q43 := (Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q31 _ q42) :); have q44 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q43
                              (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q45 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) (Concert.size p) q11 q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                              (Tropic.spot_intro q4 q15 1 q9 11 rfl rfl) _ _ q21 q1 q10 _ q45 q46 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q47 q54) :)
                            exact Classical.byContradiction q56)) (play_mod v) (play_mod w)
  unfold ideal; split <;> (first
                           | (set_option backward.isDefEq.respectTransparency false in
                              let q2 := sigma (play v) (play w)
                              let q3 := Normal.htail q2 (note a)
                              let q4 := q3 ^ 2
                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                              let q7 := Tropic.Op.neg q6 q2
                              let q8 := Tropic.Step.zero q6
                              let q9 := |q2|
                              let q10 := Tropic.Op.sub q6 q3 (q9 + |note a|)
                              let q11 := Q 502950000
                              let q12 := Tropic.Op.sub q6 |note a| q11
                              let q13 := Tropic.Step.one q6
                              let q14 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q7) fun h => q2) (Tropic.fork q6 2 (fun h => q8) fun h =>
                                                                 Tropic.Op.sub q6 q9 q7)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q9) fun h => |note a|) (Tropic.fork q6 6 (fun h => q9 + |note a|) fun h => q10))) (Tropic.fork q6 11
                                (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q3) fun h => q12) (Tropic.fork q6 10 (fun h => q11) fun h => q13)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q4) fun h => Tropic.Op.sub q6 q9 q2)
                                (Tropic.fork q6 14 (fun h => Tropic.Step.cost q6 q11) fun h => Q 503000000))) }
                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) (Tropic.Op.negRow q6 q2)
                              have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q14 3 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q7 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 4 q9 23 rfl rfl) (Tropic.Op.subRow q6 q9 q7)
                              have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                              have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q14 q9 _ (Tropic.spot_intro q6 q14 4 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 5 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 23 rfl rfl) rfl) _
                                (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 23 rfl rfl) q3 _ (@Tropic.spot_intro q6 q14 8 q3 23 rfl rfl)
                                (@Tropic.Op.subRow q6 q3 _)) _ (@Tropic.Lin.radd q6 q14 q12 _ (@Tropic.spot_intro q6 q14 9 q12 23 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 10 q11 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 5 _ 23 rfl rfl)
                                (@Tropic.Op.subRow q6 _ q11)))
                              have q19 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q18)
                              have q20 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q8)
                              have q21 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 2 q8 23 rfl rfl) q20
                              have q23 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 503000000 rfl
                              have q24 := @Iff.mp _ (¬Tropic.Cmp q6 q11 (Q 503000000) q13) (@Iff.refl _) (Q_gap q23)
                              let q25 := Scale.v accuracy
                              have q26 := Tropic.Step.cmp_link q6 q25 (Q 503000000) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q24)
                              have q27 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl)
                              have q28 := Tropic.Mag.ofUnit _ _ q25 _ (Tropic.Mag.negUnit _ _ _ q27)
                              let q34 := Tropic.Step.two q6
                              have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 _ _ (@Tropic.spot_intro q6 q14 13 _ 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q9 _
                                (Tropic.spot_intro q6 q14 4 q9 23 rfl rfl) (@Tropic.Op.subRow q6 q9 q2)) _ (@Tropic.Lin.radd q6 q14 q9 _ (Tropic.spot_intro q6 q14 4 q9 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 5 _ 23 rfl rfl) _ _
                                (@Tropic.spot_intro q6 q14 6 _ 23 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q6 q14 _ (@Tropic.Lin.radd q6 q14 q10 _ (@Tropic.spot_intro q6 q14 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 6 _ 23 rfl rfl) q3 _
                                (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) (@Tropic.Op.subRow q6 q3 _)) _ (@Tropic.Lin.radd q6 q14 q12 _ (@Tropic.spot_intro q6 q14 9 q12 23 rfl rfl) q11 _ (@Tropic.spot_intro q6 q14 10 q11 23 rfl rfl) _ _
                                (@Tropic.spot_intro q6 q14 5 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ q11)))
                              have q56 := @Iff.mp _ (Tropic.Good q6 true true q10) (@Tropic.Op.leSub q6 q3 _) (@And.right _ _ (@Normal.htail_bounds q2 _))
                              have q57 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 7 q10 23 rfl rfl) q56
                              have q59 := Tropic.spot_intro q6 q14 14 (Tropic.Step.cost q6 q11) 23 rfl rfl
                              let q60 := Tropic.Mag.join q6 q25 q11
                              have q61 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q60)
                              have q62 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q59 q61) 2
                              have q65 := fun (q63 : Tropic.Good q6 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 q8 q11) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q11 true q63)
                              have q66 := Tropic.Mag.weak q6 q14 q60 q34 q11 (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.spot_intro q6 q14 10 q11 23 rfl rfl) (Tropic.Step.cost q6 q11) (Tropic.Pack.spot (Nat.pow 23 14)) q59
                                (Tropic.Step.cost_lb q6 q11) q65 (Tropic.Mag.twoMark q6 q60)
                              have q70 := Tropic.spot_intro q6 q14 15 (Q 503000000) 23 rfl rfl
                              have q71 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q60)
                              have q72 := Tropic.Mag.weak _ _ _ _ _ _ q70 _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q24) q71
                              have q73 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) _ _ q70 q24 q26 _ q72 (@Tropic.checked q6 q14 _ 23 rfl rfl)
                              have q77 := @Iff.mp _ (Tropic.Good q6 true true q12) (Tropic.Op.leSub q6 (|note a|) q11) (note_range a)
                              have q78 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q6 q14 9 q12 23 rfl rfl) q77
                              have q92 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot
                                (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))))))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Pack.swap
                                (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 1))) 23 rfl rfl
                              have q94 := fun (q1 : ¬Scale.Mod accuracy q4) => have q31 := (fun (q29 : Tropic.Good q6 false false q3) => Tropic.Step.cmp_z q6 q25 q4 q13 q1 (@Iff.mpr _ _ (@Tropic.Step.pow_zero_link q6 q3 q4 1 rfl) q29) :);
                                have q32 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 12 q4 23 rfl rfl) _ rfl q31 :); have q33 := (Tropic.Mag.ofUnit _ _ q25 _ q32 :); have q40 := (fun
                                (q22 : Tropic.Promo q6 false q3 q2) => have q35 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q22) q31 :); have q36 := (Tropic.Mag.weak _ _ _ _ _ _
                                (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) h q35 (Tropic.Mag.rootMark q6 q25) :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q36 2) _
                                (@Tropic.Mag.times q6 q14 q25 _ (@Tropic.Mag.weak q6 q14 q25 q34 q3 _ (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q22) q31
                                (@Tropic.Mag.twoMark q6 q25)) 2) :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q33) _ q37 :); have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 12 q4 23 rfl rfl) q1 q26 _ q38 (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q39 :) :);
                                have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q40 :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q21
                                (Tropic.Pack.spot (Nat.pow 23 1)) q41 :); have q51 := (fun (q45 : Tropic.Promo q6 true q3 q2) => have q46 := (Tropic.Step.cmp_link _ q34 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) q31 :);
                                have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) h q46 (Tropic.Mag.rootMark q6 q25) :); have q48 := (Tropic.Mag.plus _ _ _ _
                                (Tropic.Mag.times _ _ _ _ q47 2) _ (@Tropic.Mag.times q6 q14 q25 _ (@Tropic.Mag.weak q6 q14 q25 q34 q3 _ (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) q2 _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl)
                                (Tropic.Step.promo_cmp _ _ _ _ q45) q31 (@Tropic.Mag.twoMark q6 q25)) 2) :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q28 _ q33) _ q48 :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 12 q4 23 rfl rfl) q1 q26 _ q49 (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :) :);
                                have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q14 1 q2 23 rfl rfl) q51 :); have q75 := (fun (q58 : Tropic.Cmp q6 q34 q3 q11) => have q67 := (Tropic.Mag.plus _ _ _ _
                                (Tropic.Mag.times _ _ _ _ q66 2) _ (@Tropic.Mag.times q6 q14 q60 _ (@Tropic.Mag.weak q6 q14 q60 q34 q3 _ (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) q11 _ (Tropic.spot_intro q6 q14 10 q11 23 rfl rfl) q58 q31
                                (Tropic.Mag.twoMark q6 q60)) 2) :); have q68 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ q27) _ (@Tropic.Mag.ofUnit q6 q14 _ _ q32)) _
                                (Tropic.Mag.plus _ _ _ _ q62 _ q67) :); have q69 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 11 q13 23 rfl rfl) _ _ (Tropic.spot_intro q6 q14 12 q4 23 rfl rfl) q1 q26 _ q68
                                (@Tropic.checked q6 q14 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q73) :) :); have q76 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                (Tropic.spot_intro q6 q14 10 q11 23 rfl rfl) q75 :); have q79 := (Tropic.Lin.plus q6 q14 true q3 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q76 (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 23 9))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q57 _ q79 :); have q84 := (fun (q81 : Tropic.Good q6 true true q3) =>
                                have q82 := (Tropic.Step.sign_zero q6 q3 (@And.left _ _ (@Normal.htail_bounds q2 _)) q81 :); have q83 := (@Iff.mpr (Tropic.Good q6 false false q4) (Tropic.Good q6 false false q3)
                                (Tropic.Step.pow_zero_link q6 q3 q4 1 rfl) q82 :); (Tropic.Step.cmp_z q6 q25 q4 q13 q1 q83 :) :); have q86 := (fun (q43 : ¬Tropic.Cmp q6 q34 q3 (Tropic.Op.sub q6 q9 q2)) =>
                                have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q14 13 _ 23 rfl rfl) q43 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q52
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q3 _ q44) _ q54 :); (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot
                                (Nat.pow 23 8)) (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))
                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q80) 0
                                (@Tropic.checked q6 q14 _ 23 rfl rfl) q84 :) :); have q87 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q86) q31 :); have q88 := (Tropic.Step.of_zero _ (Tropic.Op.sub q6 q9 q7) true
                                (Tropic.Op.maxComp q6 q2 q7 q87) :); have q89 := (Tropic.Lin.ofGood _ _ _ q3 _ _ _ (@Tropic.spot_intro q6 q14 3 _ 23 rfl rfl) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                (Nat.pow 23 3))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q57 :); have q91 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q42) _ (Tropic.Lin.plus _ _ _ _ _ q90 _ q79) :);
                                (Tropic.Lin.finish q6 q14 true q3 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q14 8 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                   (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                   (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10)))
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap
                                   (Tropic.Pack.spot (Nat.pow 23 9)))))) q91 0 q92 q84 :)
                              exact Classical.byContradiction q94)
                           | (set_option backward.isDefEq.respectTransparency false in
                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                              let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                              have q4 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q3)
                              have q6 := fun (q1 : ¬Scale.Mod accuracy 0) => Tropic.Step.cmp_z q3 (Scale.v accuracy) (Tropic.Step.zero q3) (Tropic.Step.one q3) q1 q4
                              exact Classical.byContradiction q6))

open Classical in
/-- Statistic of flag pair. -/
def hear (b : Bit) (a : G.R) (X Y : V.Flag) : G.R :=
  if b = off then X.tail Y a ^ 2 else X.d Y ^ 2

omit [Big G] in
theorem legal_hear : Legal (@hear G k C) := by unfold hear; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => plot_ite
                                                 (Plot.app (Plot.app (Plot.app (legal_internal_eq J_4) (legal_auto Bit J_4)) (Plot.app (Plot.asLegal a_1 J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4)
                                                 (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (legal_auto off J_4)) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Plot.app (Flag.legal_tail J_4) (Plot.app
                                                 (Plot.asLegal a J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))))))
                                                 (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4)))) a_4) (Plot.app (Plot.asLegal a_2 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app
                                                 (legal_ieval_const r_3 J_4) (plot_id J_4)))))) (Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_4) (Plot.app (Plot.asLegal a J_4) (Plot.app
  (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (Plot.app (legal_ieval_const r_3 J_4) (plot_id J_4))))))) (Plot.app (Plot.asLegal a_3 J_4) (Plot.app (legal_ieval_const r_3 J_4)
  (plot_id J_4)))) a_4))

def sound (G : Scale) (a : Key) : G.R := G.res (note a)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_sound : Legal (sound G) := by
  unfold sound; (set_option backward.isDefEq.respectTransparency false in
                                                      rename_i qi1
                                                      let q7 := fixed ℝ
                                                      have q10 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℝ)))
                                                      have q21 := NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))
                                                      have q34 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q35 : Tropic.Kit := { K := NSA.Obj.El q7, field := instFieldHy, order := instLinearOrderHy, strict := q34 }
                                                      let q36 := Slack 600000000
                                                      let q37 := Tropic.Step.zero q35
                                                      have q39 := fun (q33 : Tropic.Good q35 false false q36) => @Iff.mp (0 < q36) (¬Tropic.Good q35 true true q36) (Tropic.Op.ltNot q35 q37 q36) (@And.left _ _ (@Slack_growth _))
                                                        (Tropic.Step.of_zero q35 q36 true q33)
                                                      let q40 := Tropic.Step.one q35
                                                      have q41 := Tropic.Step.cmp_link q35 (Scale.v G) q36 q40 (@tall _ qi1) q39
                                                      let q42 := fun (h : ℕ) => q40
                                                      let q43 := Q 502950000
                                                      let q44 := Tropic.Step.cost q35 q43
                                                      let q45 := fun (h : ℕ) => q44
                                                      let q46 := fun (h : ℕ) => q43
                                                      let q48 := Q 509999999
                                                      let q49 := fun (h : ℕ) => q48
                                                      let q50 := Tropic.Step.cost q35 q48
                                                      let q51 := fun (h : ℕ) => q50
                                                      let q52 := fun (h : ℕ) => q36
                                                      let q54 := fun (h : ℕ) => q37
                                                      let q57 := Tropic.Mag.join q35 (Scale.v G) q43
                                                      let q58 := Tropic.Mag.join q35 q57 q48
                                                      have q59 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q35 q58)
                                                      have q64 := fun (q62 : Tropic.Good q35 false false q43) => @Iff.mp (0 < q43) (¬Tropic.Good q35 true true q43) (Tropic.Op.ltNot q35 q37 q43) (@And.left _ _ (@Q_large _))
                                                        (Tropic.Step.of_zero q35 q43 true q62)
                                                      let q65 := Tropic.Step.two q35
                                                      have q80 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El q7) q37)
                                                      have q101 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q35 q58)
                                                      have q103 := @Nat.le_of_ble_eq_true (Nat.succ 502950000) 509999999 rfl
                                                      have q104 := @Iff.mp _ (¬Tropic.Cmp q35 q43 q48 q40) (@Iff.refl _) (Q_gap q103)
                                                      have q109 := @Iff.mp _ (¬Tropic.Cmp q35 q48 q36 q40) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                      have q234 := fun (q150 : NSA.Obj.El Key) => have q152 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 0 q40 23 rfl rfl :); have q153 := (Tropic.Mag.ofUnit _ _ q58 _ (Tropic.Mag.ofOne _ _ _ q152) :); have q154 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 2 q44 23 rfl rfl :); have q155 := (Tropic.Mag.marked _ _ _ _ _ q154 (Tropic.Mag.rightMark _ _ _ _ q59) :);
                                                        have q157 := (Tropic.Op.subRow q35 (|note q150|) (Tropic.Op.neg q35 (note q150)) :); have q158 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 10 (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) 23 rfl rfl :); have q159 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 8 (Tropic.Op.neg q35 (note q150)) 23 rfl rfl :); have q160 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 11 (|note q150|) 23 rfl rfl :); have q161 := (Tropic.Lin.radd _ _ _ _ q158 _ _ q159 _ _ q160 q157 :);
                                                        have q162 := (Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 4 _ 23 rfl rfl) q43 _ (@Tropic.spot_intro q35 _ 3 q43 23 rfl rfl) _ _ q160
                                                        (@Tropic.Op.subRow q35 _ q43)) :); have q163 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 8 _ 23 rfl rfl) _ _
                                                        (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) q37 _ (@Tropic.spot_intro q35 _ 9 q37 23 (@Eq.refl (NSA.Obj.El q7) q37) rfl) (@Tropic.Op.negRow q35 _))) _
                                                        (Tropic.Lin.rzPlus _ _ _ q161 _ q162) :); have q164 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 9 q37 23 rfl rfl :); have q165 := (Tropic.Lin.ofGood _ _ false (note q150) true _ _ q164 (@Eq.refl (NSA.Obj.El q7) q37) :);
                                                        have q166 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false (note q150) _ q163) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q165 :);
                                                        have q169 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q35 _ _ _ q159 _ _ (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) q37 _ q164 (@Tropic.Op.negRow q35 _)) _ (@Tropic.Lin.rzNeg q35 _ _
                                                        (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 12 _ 23 rfl rfl) _ _ (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) _ _ q160 (@Tropic.Op.subRow q35 _ _))) :);
                                                        have q170 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 _ _ q161) _ (@Tropic.Lin.rzTimes q35 _ _ (@Tropic.Lin.radd q35 _ _ _ (@Tropic.spot_intro q35 _ 4 _ 23 rfl rfl) q43 _
                                                        (@Tropic.spot_intro q35 _ 3 q43 23 rfl rfl) _ _ q160 (@Tropic.Op.subRow q35 _ q43)) 2) :); have q171 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35
                                                        (note q150))) _ (Tropic.Lin.rzPlus _ _ _ q169 _ q170) :); have q172 := (Tropic.Lin.plus _ _ _ _ _ q171 (Tropic.Pack.spot (Nat.pow 23 9))
                                                        (@Tropic.Lin.ofGood q35 _ _ _ _ q37 _ q164 q80) :); have q173 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 4 (Tropic.Op.sub q35 |note q150| q43) 23 rfl rfl :); have q174 := (@Iff.mp _ (Tropic.Good q35 true true
                                                        (Tropic.Op.sub q35 |note q150| q43)) (Tropic.Op.leSub q35 (|note q150|) q43) (note_range q150) :); have q175 := (Tropic.Lin.ofGood _ _ _
                                                        (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) _ _ _ q173 q174 :); have q176 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 4))) q175 2 :); have q177 := (Tropic.spot_intro q35 ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h =>
                                                                                                                             note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h => Tropic.Op.sub q35 |note q150| q43) q49)))
                                                                                                                             (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150)))
                                                        (Tropic.fork q35 10 (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 3 q43 23 rfl rfl :); have q179 := (Tropic.Op.maxX q35 (note q150) (Tropic.Op.neg q35 (note q150)) :);
                                                        have q180 := (Tropic.spot_intro q35 ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45))
                                                                                                 (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h => Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51
                                                        (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10 (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150)))
                                                        (Tropic.fork q35 11 (fun h => |note q150|) fun h => Tropic.Op.sub q35 |note q150| (note q150)))) }) 12 (Tropic.Op.sub q35 |note q150| (note q150)) 23 rfl rfl :);
                                                        have q181 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) false _ _ q180 q179 :); have q194 := (Tropic.Mag.plus _ _ _ _ q153 _
                                                        (@Tropic.Mag.plus q35 _ q58 _ (@Tropic.Mag.marked q35 _ q58 q48 _ (@Tropic.spot_intro q35 _ 6 q50 23 rfl rfl) q101) _ (@Tropic.Mag.weak q35 _ q58 q65 q48 _
                                                        (@Tropic.spot_intro q35 _ 5 q48 23 rfl rfl) q50 _ (@Tropic.spot_intro q35 _ 6 q50 23 rfl rfl) (Tropic.Step.cost_lb q35 q48) (Tropic.Step.cmp_z _ _ _ _ q104)
                                                        (Tropic.Mag.twoMark q35 q58))) :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ q152 _ _ (@Tropic.spot_intro q35 _ 5 q48 23 rfl rfl) q104 q41 _ q194
                                                        (@Tropic.checked q35 _ _ 23 rfl rfl) :); have q210 := (Tropic.spot_intro q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) 1 (note q150) 23 rfl rfl :); have q213 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub q35 |note q150| q43) false _ _ q180 q179 :);
                                                        have q214 := (Tropic.Op.maxY q35 (note q150) (Tropic.Op.neg q35 (note q150)) :); have q215 := (Tropic.Lin.ofGood _ _ true (Tropic.Op.sub q35 |note q150| q43) false _ _ q158 q214 :);
                                                        have q219 := (Tropic.Lin.ofZero _ _ true (Tropic.Op.sub q35 |note q150| q43) _ (Tropic.Lin.rzPlus _ _ _ q169 _ q170) :); have q220 := (Tropic.Lin.ofGood _ _ _
                                                        (Tropic.Op.sub q35 |note q150| q43) _ _ _ q164 q80 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ q219 (Tropic.Pack.spot (Nat.pow 23 9)) q220 :); have q230 := (Tropic.checked q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl :); have q233 := (fun (q151 : ¬Scale.Mod G
                                                        (note q150)) => have q184 := (Tropic.Step.cmp_z q35 (Scale.v G) (note q150) q40 q151 :); have q197 := (fun (q167 : Tropic.Cmp q35 q65 (note q150)
                                                        (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150)))) => have q186 := (fun (q183 : Tropic.Good q35 true true (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35
                                                        (note q150)))) => Tropic.Step.cmp_link _ _ _ _ q167 q184 (@Tropic.Step.sign_zero q35 _ (@Tropic.Op.maxY q35 _ _) q183) :); have q188 := (fun (q168 : ¬Tropic.Cmp q35 q65
                                                        (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) q43) => have q178 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q177 q168) 2 :); have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q181 _ (Tropic.Lin.plus _ _ _ _ _ q178 _ q176) :);
                                                        (Tropic.Lin.finish q35 ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46
                                                                                    (Tropic.fork q35 4 (fun h => Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h =>
                                                        Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10 (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h =>
                                                        |note q150|) fun h => Tropic.Op.sub q35 |note q150| (note q150)))) }) true (Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) true (Tropic.Pack.spot (Nat.pow 23 10)) q158
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot
                                                        (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot
                                                        (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus
                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q172 _ q182) 0 (@Tropic.checked q35 _ _ 23 rfl rfl) q186 :) :); have q189 := (Tropic.Mag.weak _ _ _ _ _ _ q158 _ _
                                                        (@Tropic.spot_intro q35 _ 3 q43 23 rfl rfl) (Classical.byContradiction q188) (@Tropic.Step.cmp_link q35 q65 _ _ q167 q184) (Tropic.Mag.twoMark q35 q58) :);
                                                        have q190 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q35 _ q58 q65 _ _ (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) _ _ q158 q167 (@Tropic.Step.cmp_z q35 _ _ q40 q151)
                                                        (Tropic.Mag.twoMark q35 q58)) _ q189 :); have q191 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q35 _ q58 q65 q43 _ (@Tropic.spot_intro q35 _ 3 q43 23 rfl rfl) q44 _ q154
                                                        (Tropic.Step.cost_lb q35 q43) q64 (Tropic.Mag.twoMark q35 q58)) _ q190 :); have q192 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q155) _ q191 :);
                                                        have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ q152 _ _ (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) q151 q41 _ q192 (@Tropic.checked q35 _ _ 23 rfl rfl) :);
                                                        have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q195) (@Tropic.Mag.forceOut q35 _ q58 q48 q40 _ q152 q36 _
                                                        (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q109 q41 _ (@Tropic.Mag.weak q35 _ q58 _ q36 _ (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q40 _ q152 (@tall _ qi1) q39
                                                        (Tropic.Mag.leftMark _ _ _ _ q59)) (@Tropic.checked q35 _ _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q196 :) :); have q198 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q158 q197 :);
                                                        have q203 := (fun (q199 : Tropic.Cmp q35 q65 (note q150) q43) => have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q153 _ q155) _ (@Tropic.Mag.plus q35 _ q58 _
                                                        (@Tropic.Mag.weak q35 _ q58 q65 q43 _ q177 q44 _ q154 (Tropic.Step.cost_lb q35 q43) q64 (Tropic.Mag.twoMark q35 q58)) _ (@Tropic.Mag.weak q35 _ q58 q65 _ _
                                                        (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) q43 _ q177 q199 q184 (Tropic.Mag.twoMark q35 q58))) :); have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ q152 _ _
                                                        (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) q151 q41 _ q200 (@Tropic.checked q35 _ _ 23 rfl rfl) :); have q202 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q201 q195)
                                                        (@Tropic.Mag.forceOut q35 _ q58 q48 q40 _ q152 q36 _ (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q109 q41 _ (@Tropic.Mag.weak q35 _ q58 _ q36 _
                                                        (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q40 _ q152 (@tall _ qi1) q39 (Tropic.Mag.leftMark _ _ _ _ q59)) (@Tropic.checked q35 _ _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q202 :) :);
                                                        have q204 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q177 q203 :); have q209 := (fun (q156 : ¬Tropic.Cmp q35 q65 (note q150) (Tropic.Op.sub q35 |note q150| q43)) =>
                                                        have q205 := (Tropic.Lin.ofSmall _ _ false _ false _ _ q173 q156 :); have q206 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q204 (Tropic.Pack.spot
                                                        (Nat.pow 23 4)) q205 :); have q207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q198 _ q206 :); (Tropic.Lin.finish q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) false (note q150) true (Tropic.Pack.spot (Nat.pow 23 1)) (@Tropic.spot_intro q35 _ 1 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q207) 0 (@Tropic.checked q35 _ _ 23 rfl rfl) q184 :) :);
                                                        have q211 := (Tropic.Mag.weak _ _ _ _ _ _ q210 _ _ q173 (Classical.byContradiction q209) q184 (Tropic.Mag.twoMark q35 q58) :); have q224 := (fun (q222 : Tropic.Good q35 true false
                                                        (Tropic.Op.sub q35 |note q150| q43)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q209) q184 (@Tropic.Step.sign_zero q35 _ q222 q174) :); have q226 := (fun
                                                        (q212 : ¬Tropic.Cmp q35 q65 (Tropic.Op.sub q35 |note q150| q43) q43) => have q216 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))
                                                        (Tropic.Lin.ofSmall _ _ true _ true _ _ q177 q212) 2 :); have q217 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q215 _ q216 :); have q218 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.spot (Nat.pow 23 12)) q213 _ q217 :); (Tropic.Lin.finish q35
                                                        ({ base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => note q150) q45)) (Tropic.fork q35 3 q46 (Tropic.fork q35 4 (fun h =>
                                                             Tropic.Op.sub q35 |note q150| q43) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => Tropic.Op.sub q35 |note q150| (Tropic.Op.neg q35 (note q150))) (Tropic.fork q35 11 (fun h => |note q150|) fun h =>
                                                        Tropic.Op.sub q35 |note q150| (note q150)))) }) true (Tropic.Op.sub q35 |note q150| q43) false (Tropic.Pack.spot (Nat.pow 23 4)) q173 (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10))
                                                        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q221 _ q218) 1 (@Tropic.checked q35 _ _ 23 rfl rfl) q224 :) :);
                                                        have q227 := (Tropic.Mag.weak _ _ _ _ _ _ q173 _ _ q177 (Classical.byContradiction q226) (@Tropic.Step.cmp_link q35 q65 _ _ (Classical.byContradiction q209) q184)
                                                        (Tropic.Mag.twoMark q35 q58) :); have q228 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q35 _ q58 q65 q43 _ (@Tropic.spot_intro q35 _ 3 q43 23 rfl rfl) q44 _ q154
                                                        (Tropic.Step.cost_lb q35 q43) q64 (Tropic.Mag.twoMark q35 q58)) _ (Tropic.Mag.plus _ _ _ _ q211 _ q227) :); have q229 := (Tropic.Mag.plus _ _ _ _
                                                        (Tropic.Mag.plus _ _ _ _ q153 _ q155) _ q228 :); have q231 := (Tropic.Mag.forceOut _ _ _ _ _ _ q152 _ _ q210 q151 q41 _ q229 q230 :); have q232 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q231 q195) (@Tropic.Mag.forceOut q35 _ q58 q48 q40 _ q152 q36 _ (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q109 q41 _ (@Tropic.Mag.weak q35 _ q58 _ q36 _
                                                        (@Tropic.spot_intro q35 _ 7 q36 23 rfl rfl) q40 _ q152 (@tall _ qi1) q39 (Tropic.Mag.leftMark _ _ _ _ q59)) (@Tropic.checked q35 _ _ 23 rfl rfl)) :); (Tropic.Mag.finish _ _ q232 :) :);
                                                        (Classical.byContradiction q233 :)
                                                      exact fun (q1 : Probe) => have q149 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El Key) (q5 : Plot q4) => have q9 := (fun
                                                        (q6 : NSA.Obj.El q2.obj) => @instAddHy._proof_1 ℝ Real.instAdd (-limit) (hnatCast (hval (q4 q6)) * step) :); have q11 := (@legal_auto _ _ _ q10 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                        ℝ) q7 Transfer.Prog.empty (-limit)) q2 :); have q14 := (fun (q12 : NSA.Obj.El q2.obj) => @instMulHy._proof_1 ℝ Real.instMul (hnatCast (hval (q4 q12))) step :);
                                                        have q15 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q2 :); have q18 := (fun (q16 : NSA.Obj.El q2.obj) => @hnatCast._proof_1 ℝ Real.instNatCast
                                                        (hval (q4 q16)) :); have q20 := (fun (q19 : NSA.Obj.El q2.obj) => @hval._proof_1 (count + 1) (q4 q19) :); have q22 := (@legal_auto _ _ _ q21 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
                                                        (fixed ℕ) Transfer.Prog.empty (count + 1)) q2 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => Fin ρ.2) q22 q5 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℕ) _ _
                                                        (fun i => hval (q4 i)) q15 (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q23) :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => hnatCast (hval (q4 i))) q15
                                                        (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q24) :); have q26 := (@legal_auto _ _ _ (NSA.instAllLegalEl q7) step q2 :); have q27 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q14
                                                        (Transfer.Prog.plot_push _ (fun ρ => ℝ) q25 q26) :); have q28 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q9 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q11 q27) :);
                                                        have q29 := (@Plot.app _ _ _ _ _ _ _ _ (@Scale.legal_res' G q2) (fun i => note (q4 i)) q28 :); have q147 : (∀ (q30 : NSA.Obj.El q2.obj), Scale.Mod G (note (q4 q30))) := (fun
                                                        (q30 : NSA.Obj.El q2.obj) => let q32 := (note (q4 q30) :); let q47 := (Tropic.Op.sub q35 |q32| q43 :); let q53 := (Tropic.Op.neg q35 q32 :); let q55 := (Tropic.Op.sub q35 |q32| q53 :);
                                                        let q56 : (Tropic.Basis q35) := { base := 23, env := Tropic.fork q35 5 (Tropic.fork q35 2 (Tropic.fork q35 0 q42 (Tropic.fork q35 1 (fun h => q32) q45)) (Tropic.fork q35 3 q46
                                                                                            (Tropic.fork q35 4 (fun h => q47) q49))) (Tropic.fork q35 8 (Tropic.fork q35 6 q51 (Tropic.fork q35 7 q52 fun h => q53)) (Tropic.fork q35 10
                                                        (Tropic.fork q35 9 q54 fun h => q55) (Tropic.fork q35 11 (fun h => |q32|) fun h => Tropic.Op.sub q35 |q32| q32))) }; have q60 := (Tropic.Mag.marked _ _ _ _ _
                                                        (Tropic.spot_intro q35 q56 2 q44 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q59) :); have q61 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q35 _ _ _ (@Tropic.Mag.ofOne q35 _ _
                                                        (@Tropic.spot_intro q35 _ 0 q40 23 rfl rfl))) _ q60 :); have q66 := (Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 2 q44 23 rfl rfl) (Tropic.Step.cost_lb q35 q43) q64 (Tropic.Mag.twoMark q35 q58) :); have q68 := (Tropic.Lin.radd _ _ _ _
                                                        (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 8 q53 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 11 (|q32|) 23 rfl rfl) (Tropic.Op.subRow q35
                                                        (|q32|) q53) :); have q69 := (Tropic.Lin.rzPlus _ _ _ q68 _ (@Tropic.Lin.rzNeg q35 q56 _ (@Tropic.Lin.radd q35 q56 q47 _ (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) q43 _
                                                        (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 11 (|q32|) 23 rfl rfl) (@Tropic.Op.subRow q35 _ q43))) :); have q70 := (Tropic.Lin.rzPlus _ _ _
                                                        (@Tropic.Lin.rzNeg q35 q56 _ (@Tropic.Lin.radd q35 q56 q53 _ (@Tropic.spot_intro q35 q56 8 q53 23 rfl rfl) q32 _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) q37 _
                                                        (@Tropic.spot_intro q35 q56 9 q37 23 rfl rfl) (@Tropic.Op.negRow q35 q32))) _ q69 :); have q71 := (Tropic.Lin.ofGood _ _ false q32 true _ _
                                                        (Tropic.spot_intro q35 q56 9 q37 23 rfl rfl) rfl :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q32 _ q70) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 9))) q71 :); have q76 := (Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q35 q56 8 q53 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 9 q37 23 rfl rfl) (Tropic.Op.negRow q35 q32) :); have q77 := (Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q35 q56 _ (@Tropic.Lin.radd q35 q56 _ _
                                                        (@Tropic.spot_intro q35 q56 12 _ 23 rfl rfl) q32 _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 11 (|q32|) 23 rfl rfl)
                                                        (@Tropic.Op.subRow q35 _ q32))) :); have q78 := (Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q35 q56 _ q68) _ (@Tropic.Lin.rzTimes q35 q56 _ (@Tropic.Lin.radd q35 q56 q47 _
                                                        (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) q43 _ (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 11 (|q32|) 23 rfl rfl)
                                                        (@Tropic.Op.subRow q35 _ q43)) 2) :); have q79 := (Tropic.Lin.ofZero _ _ true q55 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q78) :); have q81 := (Tropic.Lin.ofGood _ _ _ q55 _ _ _
                                                        (Tropic.spot_intro q35 q56 9 q37 23 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.spot (Nat.pow 23 9)) q81 :); have q85 := (@Iff.mp _
                                                        (Tropic.Good q35 true true q47) (Tropic.Op.leSub q35 (|q32|) q43) (note_range (q4 q30)) :); have q86 := (Tropic.Lin.ofGood _ _ _ q55 _ _ _
                                                        (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) q85 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q86 2 :);
                                                        have q88 := (Tropic.Lin.ofGood _ _ true q55 false _ _ (@Tropic.spot_intro q35 q56 12 _ 23 rfl rfl) (Tropic.Op.maxX q35 q32 q53) :); have q100 := (Tropic.Mag.ofOne _ _ _
                                                        (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) :); have q102 := (Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q35 q56 6 q50 23 rfl rfl) q101 :);
                                                        have q105 := (Tropic.Mag.weak _ _ _ q65 _ _ (Tropic.spot_intro q35 q56 5 q48 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 6 q50 23 rfl rfl) (Tropic.Step.cost_lb q35 q48)
                                                        (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q35 q58) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q58 _ q100) _ (Tropic.Mag.plus _ _ _ _ q102 _ q105) :);
                                                        have q107 := (Tropic.checked q35 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 5))))))) 23 rfl rfl :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 5 q48 23 rfl rfl) q104 q41 _ q106 q107 :); have q110 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q56 7 q36 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) (@tall _ qi1) q39 (Tropic.Mag.leftMark _ _ _ _ q59) :); have q111 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 7 q36 23 rfl rfl) q109 q41 _ q110 (@Tropic.checked q35 q56 _ 23 rfl rfl) :);
                                                        have q127 := (Tropic.Lin.ofGood _ _ true q47 false _ _ (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) (Tropic.Op.maxY q35 q32 q53) :);
                                                        have q131 := (Tropic.Lin.ofGood _ _ true q47 false _ _ (@Tropic.spot_intro q35 q56 12 _ 23 rfl rfl) (Tropic.Op.maxX q35 q32 q53) :); have q133 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _
                                                        (Tropic.spot_intro q35 q56 9 q37 23 rfl rfl) q80 :); have q134 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q35 q56 _ q47 _ (Tropic.Lin.rzPlus _ _ _ q77 _ q78)) (Tropic.Pack.spot
                                                        (Nat.pow 23 9)) q133 :); have q143 := (Tropic.checked q35 q56 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) 23 rfl rfl :); have q146 := (fun
                                                        (q31 : ¬Scale.Mod G q32) => have q113 := (fun (q73 : Tropic.Cmp q35 q65 q32 q55) => have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) q73 (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31) (Tropic.Mag.twoMark q35 q58) :); have q93 := (fun
                                                        (q90 : Tropic.Good q35 true true q55) => have q91 := (Tropic.Step.sign_zero _ q55 (Tropic.Op.maxY q35 q32 q53) q90 :); (Tropic.Step.cmp_link _ _ _ _ q73 (Tropic.Step.cmp_z q35
                                                        (Scale.v G) q32 q40 q31) q91 :) :); have q95 := (fun (q75 : ¬Tropic.Cmp q35 q65 q55 q43) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                        (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) q75 :); have q84 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q83 2 :);
                                                        have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q88 _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q87) :); (Tropic.Lin.finish q35 q56 true q55 true (Tropic.Pack.spot
                                                        (Nat.pow 23 10)) (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9)))
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q82 _ q89) 0 (@Tropic.checked q35 q56 _ 23 rfl rfl) q93 :) :); have q96 := (Tropic.Step.cmp_link _ _ _ _ q73
                                                        (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31) :); have q97 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) (Classical.byContradiction q95) q96 (Tropic.Mag.twoMark q35 q58) :); have q98 := (Tropic.Mag.plus _ _ _ _ q66 _
                                                        (Tropic.Mag.plus _ _ _ _ q74 _ q97) :); have q99 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) q31 q41 _ (Tropic.Mag.plus _ _ _ _ q61 _ q98) (@Tropic.checked q35 q56 _ 23 rfl rfl) :); have q112 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q99 q108) q111 :); (Tropic.Mag.finish _ _ q112 :) :); have q114 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                        (Tropic.spot_intro q35 q56 10 q55 23 rfl rfl) q113 :); have q118 := (fun (q115 : Tropic.Cmp q35 q65 q32 q43) => have q116 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                        (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) q31 q41 _ (@Tropic.Mag.plus q35 q56 q58 _ q61 _ (@Tropic.Mag.plus q35 q56 q58 _ q66 _
                                                        (@Tropic.Mag.weak q35 q56 q58 q65 q32 _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) q43 _ (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) q115 (Tropic.Step.cmp_z q35
                                                        (Scale.v G) q32 q40 q31) (Tropic.Mag.twoMark q35 q58)))) (@Tropic.checked q35 q56 _ 23 rfl rfl) :); have q117 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q116 q108) q111 :); (Tropic.Mag.finish _ _ q117 :) :); have q119 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                        (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) q118 :); have q124 := (fun (q67 : ¬Tropic.Cmp q35 q65 q32 q47) => have q120 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                        (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) q67 :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 3)) q119 (Tropic.Pack.spot (Nat.pow 23 4)) q120 :);
                                                        have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q114 _ q121 :); (Tropic.Lin.finish q35 q56 false q32 true (Tropic.Pack.spot (Nat.pow 23 1))
                                                        (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q122) 0
                                                        (@Tropic.checked q35 q56 _ 23 rfl rfl) (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31) :) :); have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) (Classical.byContradiction q124) (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31) (Tropic.Mag.twoMark q35 q58) :); have q137 := (fun
                                                        (q135 : Tropic.Good q35 true false q47) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31)
                                                        (Tropic.Step.sign_zero _ _ q135 q85) :); have q139 := (fun (q126 : ¬Tropic.Cmp q35 q65 q47 q43) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                        (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) q126 :); have q129 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q128 2 :);
                                                        have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 10)) q127 _ q129 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 12)) q131 _ q130 :);
                                                        (Tropic.Lin.finish q35 q56 true q47 false (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 11))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 23 11)))) 2))) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.times
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q132) 1 (@Tropic.checked q35 q56 _ 23 rfl rfl) q137 :) :);
                                                        have q140 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q124) (Tropic.Step.cmp_z q35 (Scale.v G) q32 q40 q31) :); have q141 := (Tropic.Mag.weak _ _ _ _ _ _
                                                        (Tropic.spot_intro q35 q56 4 q47 23 rfl rfl) _ _ (Tropic.spot_intro q35 q56 3 q43 23 rfl rfl) (Classical.byContradiction q139) q140 (Tropic.Mag.twoMark q35 q58) :);
                                                        have q142 := (Tropic.Mag.plus _ _ _ _ q66 _ (Tropic.Mag.plus _ _ _ _ q125 _ q141) :); have q144 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q35 q56 0 q40 23 rfl rfl) _ _
                                                        (Tropic.spot_intro q35 q56 1 q32 23 rfl rfl) q31 q41 _ (Tropic.Mag.plus _ _ _ _ q61 _ q142) q143 :); have q145 := (Tropic.Mag.joinOut _ _ _ _
                                                        (Tropic.Mag.joinOut _ _ _ _ q144 q108) q111 :); (Tropic.Mag.finish _ _ q145 :) :); (Classical.byContradiction q146 :) :); (@Plot.app _ _ _ _ _ _ _ _ q29 q147 (plot_proof q147) :) :);
                                                        (@plot_fun q1 (fun i => NSA.Obj.El Key) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn Key) (fun i x =>
                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i a => Scale.res' G (note a) (q234 a)) q149 :))

/-- Lane-averaged statistic. -/
def report (X : Sheet p V) (b : Bit) (a : Key)
    (g : HPerm (Packet p.I)) (v w : Pad p) :=
  ravg fun l => hear b (sound G a) (X v (relay g l)) (X w l)

set_option maxRecDepth 100000 in
theorem legal_report : Legal (@report p G k C) := by unfold report; (set_option backward.isDefEq.respectTransparency false in
                                                                              rename_i qi1
                                                                              let q10 := internalSpace Dyn
                                                                              let q11 := Space.hom q10 (Space.hom q10 (Flag.space C))
                                                                              let q23 := HPerm (Packet p.I)
                                                                              let q33 := Lane p.I lanes
                                                                              have q39 := @instHFiniteArr _ _ (Concert.finite p) (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                              have q40 := @instHFiniteProdObj _ _ q39 (@instHFiniteFixedOfFinite _ Bool.instFinite)
                                                                              have q64 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                                                              have q69 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × ℕ) × Type)))
                                                                              let q78 := Space.witness q10
                                                                              have q81 := @instHFiniteArr _ _ (instHFiniteHFin lanes) q40
                                                                              have q82 := @lane_nonempty p.I lanes
                                                                              let q85 := Space.hom q10 q78
                                                                              let q88 := Space.hom q10 q85
                                                                              let q91 := Space.hom q10 q88
                                                                              let q94 := Space.hom q10 q91
                                                                              let q97 := Space.hom q10 q94
                                                                              exact fun (q1 : Probe) => have q99 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) =>
                                                                                have q96 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : (j : NSA.Obj.El q6.obj) → Sheet p (q4 (ieval q7 j))) (q9 : Plot q8) =>
                                                                                have q93 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El Bit) (q15 : Plot q14) => have q90 := (fun
                                                                                (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El Key) (q19 : Plot q18) => have q87 := (fun (q20 : Probe)
                                                                                (q21 : NSA.Obj.El (Arr q20.obj q16.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q23) (q24 : Plot q22) => have q84 := (fun (q25 : Probe) (q26 : NSA.Obj.El
                                                                                (Arr q25.obj q20.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (Pad p)) (q28 : Plot q27) => have q80 := (fun (q29 : Probe) (q30 : NSA.Obj.El
                                                                                (Arr q29.obj q25.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El (Pad p)) (q32 : Plot q31) => have q34 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                                                                (GermKit.U.standard Type)) q33 q29 :); have q36 := (fun (q35 : NSA.Obj.El q29.obj) => instTestableTrack p :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
                                                                                (@legal_ravg G q29) q34) q36 (plot_proof q36) :); have q41 := (fun (q38 : NSA.Obj.El q29.obj) => @instHFiniteArr _ _ (instHFiniteHFin lanes) q40 :);
                                                                                have q42 := (@Plot.app _ _ _ _ _ _ _ _ q37 q41 (plot_proof q41) :); have q44 := (fun (q43 : NSA.Obj.El q29.obj) => @lane_nonempty p.I lanes :);
                                                                                have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 q44 (plot_proof q44) :); have q77 := (fun (q46 : Probe) (q47 : NSA.Obj.El (Arr q46.obj q29.obj))
                                                                                (q48 : NSA.Obj.El q46.obj → NSA.Obj.El q33) (q49 : Plot q48) => have q50 := (Plot.app (@legal_ieval_const q46.obj q29.obj q47 q46) (plot_id q46) :);
                                                                                have q51 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q46) q50 :); have q52 := (Plot.app (@legal_ieval_const q25.obj q20.obj q26 q46) q51 :);
                                                                                have q53 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q46) q52 :); have q54 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q46) q53 :);
                                                                                have q55 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q46) q54 :); have q56 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q46) q55 :);
                                                                                have q57 := (Plot.app (@legal_hear G k C q46) (Plot.app (Plot.asLegal q5 q46) q56) :); have q58 := (Plot.app q57 (Plot.app (Plot.asLegal q15 q46) q54) :);
                                                                                have q59 := (Plot.app (@legal_sound _ qi1 q46) (Plot.app (Plot.asLegal q19 q46) q53) :); have q60 := (Plot.app (Plot.app (Plot.asLegal q9 q46) q55) (Plot.app
                                                                                (Plot.asLegal q28 q46) q51) :); have q63 := (fun (q61 : NSA.Obj.El q46.obj) => @HEquiv.eval._proof_1 q33 q33 (relay (q22 (ieval q26 (ieval q30
                                                                                (ieval q47 q61))))) (q48 q61) :); have q65 := (@legal_auto _ _ _ q64 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                                                                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q33) q33) q46 :); have q68 := (fun (q66 : NSA.Obj.El q46.obj) =>
                                                                                @relay._proof_1 p.I lanes (q22 (ieval q26 (ieval q30 (ieval q47 q66)))) :); have q70 := (@legal_auto _ _ _ q69 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                                                                                (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty lanes) p.I) q46 :);
                                                                                have q71 := (Transfer.Prog.plot_push _ (fun ρ => (ρ.2 → Bool) ≃ (ρ.2 → Bool)) q70 (Plot.app (Plot.asLegal q24 q46) q52) :);
                                                                                have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ (fun i => relay (q22 (ieval q26 (ieval q30 (ieval q47 i))))) q65
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q68 q71) :); have q73 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q72 q49 :);
                                                                                have q74 := (@Plot.app _ _ _ _ _ _ _ _ q60 (fun i => HEquiv.eval (relay (q22 (ieval q26 (ieval q30 (ieval q47 i))))) (q48 i))
                                                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q63 q73) :); have q75 := (Plot.app (Plot.app (Plot.asLegal q9 q46) q55) (Plot.app (Plot.asLegal q32 q46) q50) :);
                                                                                (Plot.app (Plot.app (Plot.app q58 q59) q74) (Plot.app q75 q49) :) :); have q79 := (@plot_fun q29 (fun i => NSA.Obj.El q33) (fun i x => Scale.R G) q10 q78
                                                                                (fun i => instLawElInternalSpaceDyn q33) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i l => hear (q14 (ieval q17 (ieval q21 (ieval q26
                                                                                (ieval q30 i))))) (sound G (q18 (ieval q21 (ieval q26 (ieval q30 i))))) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i))))) (q27 (ieval q30 i))
                                                                                (HEquiv.eval (relay (q22 (ieval q26 (ieval q30 i)))) l)) (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 (ieval q30 i))))) (q31 i) l)) q77 :);
                                                                                (Plot.app q45 q79 :) :); (@plot_fun q25 (fun i => NSA.Obj.El (Pad p)) (fun i x => Scale.R G) q10 q78 (fun i => instLawElInternalSpaceDyn (Pad p)) (fun i x =>
                                                                                Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => ravg fun l => hear (q14 (ieval q17 (ieval q21 (ieval q26 i)))) (sound G (q18 (ieval q21 (ieval q26 i))))
                                                                                (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i)))) (q27 i) (HEquiv.eval (relay (q22 (ieval q26 i))) l)) (q8 (ieval q13 (ieval q17 (ieval q21
                                                                                (ieval q26 i)))) w l)) q80 :) :); (@plot_fun q20 (fun i => NSA.Obj.El (Pad p)) (fun i x => NSA.Obj.El (Pad p) → Scale.R G) q10 q85 (fun i =>
                                                                                instLawElInternalSpaceDyn (Pad p)) (fun i x => instLawForallHom) (fun i v w => ravg fun l => hear (q14 (ieval q17 (ieval q21 i))) (sound G (q18 (ieval q21 i)))
                                                                                (q8 (ieval q13 (ieval q17 (ieval q21 i))) v (HEquiv.eval (relay (q22 i)) l)) (q8 (ieval q13 (ieval q17 (ieval q21 i))) w l)) q84 :) :); (@plot_fun q16 (fun i =>
                                                                                NSA.Obj.El q23) (fun i x => NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q10 q88 (fun i => instLawElInternalSpaceDyn q23) (fun i x => instLawForallHom)
                                                                                (fun i g v w => ravg fun l => hear (q14 (ieval q17 i)) (sound G (q18 i)) (q8 (ieval q13 (ieval q17 i)) v (HEquiv.eval (relay g) l)) (q8 (ieval q13
                                                                                (ieval q17 i)) w l)) q87 :) :); (@plot_fun q12 (fun i => NSA.Obj.El Key) (fun i x => NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El
                                                                                (Pad p) → Scale.R G) q10 q91 (fun i => instLawElInternalSpaceDyn Key) (fun i x => instLawForallHom) (fun i a g v w => ravg fun l => hear (q14 i) (sound G a) (q8
                                                                                (ieval q13 i) v (HEquiv.eval (relay g) l)) (q8 (ieval q13 i) w l)) q90 :) :); (@plot_fun q6 (fun i => NSA.Obj.El Bit) (fun i x =>
                                                                                NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q10 q94 (fun i => instLawElInternalSpaceDyn Bit) (fun i x =>
                                                                                instLawForallHom) (fun i b a g v w => ravg fun l => hear b (sound G a) (q8 i v (HEquiv.eval (relay g) l)) (q8 i w l)) q93 :) :); (@plot_fun q2 (fun i => Sheet p
                                                                                (q4 i)) (fun i x => NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q11 q97 (fun i => instLawForallHom)
                                                                                (fun i x => instLawForallHom) (fun i X b a g v w => ravg fun l => hear b (sound G a) (X v (HEquiv.eval (relay g) l)) (X w l)) q96 :) :);
                                                                                (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Sheet p x → NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El
                                                                                   (Pad p) → Scale.R G) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1}) (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom q11 q97) (fun i =>
                                                                                   instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X b a g v w => ravg fun l => hear b (sound G a) (X v (HEquiv.eval
                                                                                   (relay g) l)) (X w l)) q99 :))

/-- Defect, in unnormalized units like `report`. -/
def defect (X : Sheet p V) (b : Bit) (a : Key) (g : HPerm (Packet p.I)) (v w : Pad p) :=
  report X b a g v w - G.res (ideal b a v w) * V.dim

set_option maxRecDepth 100000 in
theorem legal_defect : Legal (@defect p G k C) := by
  change Legal (fun {V} (X : Sheet p V) b a g v w =>
    report X b a g v w - G.res' (ideal b a v w) (by (set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1
                                                     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                     let q5 := Q 503000000
                                                     let q6 := Tropic.Step.zero q4
                                                     have q8 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 q6 q5) (@And.left _ _ (@Q_large _))
                                                       (Tropic.Step.of_zero q4 q5 true q2)
                                                     let q9 := Scale.v accuracy
                                                     let q10 := Tropic.Step.one q4
                                                     have q11 := Tropic.Step.cmp_link q4 q9 q5 q10 (@And.right _ _ (@QS_cmp _)) q8
                                                     let q12 := Tropic.Step.cost q4 q9
                                                     let q13 := Q 509999999
                                                     let q14 := Slack 600000000
                                                     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                     let q16 := Tropic.Op.sub q4 2 q9
                                                     let q17 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q10) (Tropic.fork q4 2 (fun h => q9) fun h => q13))
                                                                                        (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q13) fun h => q14) (Tropic.fork q4 6 (fun h => ideal b a v w) (Tropic.fork q4 7
                                                       (fun h => 2) fun h => q16))) }
                                                     have q18 := Tropic.spot_intro q4 q17 4 (Tropic.Step.cost q4 q13) 11 rfl rfl
                                                     let q19 := Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q13) (Scale.v G)
                                                     have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q19)
                                                     have q21 := Tropic.Mag.marked _ _ _ _ _ q18 (Tropic.Mag.rightMark _ _ _ _ q20)
                                                     have q22 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
                                                     have q23 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q13 q10) (@Iff.refl _) (Q_gap q22)
                                                     let q24 := Tropic.Step.two q4
                                                     have q25 := Tropic.Mag.weak q4 q17 q19 q24 q13 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q17 3 q13 11 rfl rfl) (Tropic.Step.cost q4 q13) (Tropic.Pack.spot
                                                       (Nat.pow 11 4)) q18 (Tropic.Step.cost_lb q4 q13) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q4 q19)
                                                     have q26 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q10 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q21 _ q25)
                                                     have q27 := Tropic.checked q4 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap
                                                       (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                                     have q28 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q17 3 q13 11 rfl rfl) q23 q11 _ q26 q27
                                                     have q29 := @Iff.mp _ (¬Tropic.Cmp q4 q13 q14 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                     have q32 := fun (q30 : Tropic.Good q4 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 q6 q14) (@And.left _ _ (@Slack_growth _))
                                                       (Tropic.Step.of_zero q4 q14 true q30)
                                                     have q33 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 5 q14 11 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) (@tall _ qi1) q32 (@Tropic.Mag.rightMark q4 q19 _ _
                                                       (Tropic.Mag.rootMark q4 q19))
                                                     have q34 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q4 q17 5 q14 11 rfl rfl) q29 q11 _ q33 (@Tropic.checked q4 q17 _ 11 rfl rfl)
                                                     have q35 := Tropic.spot_intro q4 q17 6 (ideal b a v w) 11 rfl rfl
                                                     have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl)
                                                     have q38 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q37)
                                                     have q40 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q37)
                                                     have q43 := fun (q41 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q41)
                                                     have q51 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q4 q17 _ (@Tropic.Lin.rscale q4 q17 _ _ (@Tropic.spot_intro q4 q17 7 _ 11 rfl rfl) q10 _
                                                       (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q17 q16 _ (@Tropic.spot_intro q4 q17 8 q16 11 rfl rfl) q9 _
                                                       (Tropic.spot_intro q4 q17 2 q9 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q17 7 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q9)))
                                                     have q53 := @Iff.mp _ (Tropic.Good q4 true true q16) (Tropic.Op.leSub q4 2 q9) (Scale.two_le (QS 503000000))
                                                     have q54 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q4 q17 8 q16 11 rfl rfl) q53
                                                     have q57 := fun (q50 : ¬Tropic.Promo q4 true q10 q9) => have q52 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q17 2 q9 11 rfl rfl) q50 :);
                                                       have q55 := (Tropic.Lin.plus q4 q17 true q10 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) q54 :);
                                                       (Tropic.Lin.finish q4 q17 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q55) 1 (@Tropic.checked q4 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                     have q58 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q57)
                                                     have q59 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 2 q9 11 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) (@And.left _ _ (@QS_cmp _))
                                                       (Tropic.Step.cmp_link _ q24 _ _ q58 q11) (Tropic.Mag.leftMark _ _ _ _ q20)
                                                     have q65 := fun (q1 : ¬Scale.Mod G (ideal b a v w)) => have q36 := (Tropic.Step.cmp_z q4 (Scale.v G) (ideal b a v w) q10 q1 :); have q48 := (fun (q39 : Tropic.Cmp q4 q24 q12 q10) =>
                                                       have q44 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 11 rfl rfl) _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) q39 q43 (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                                                       have q45 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q40 _ q44) (@Tropic.checked q4 q17 _ 11 rfl rfl) :);
                                                       have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) (@ideal_mod p b a v w) q36 q45 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) _ _ q35 q1 q11 _ q46 (@Tropic.checked q4 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q47 :) :);
                                                       have q49 := (Tropic.Mag.weak q4 q17 q19 q24 q12 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q17 0 q12 11 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 11 2))
                                                       (Tropic.spot_intro q4 q17 2 q9 11 rfl rfl) (Tropic.Step.cost_ub _ _ q48) q43 (Tropic.Mag.twoMark q4 q19) :); have q60 := (Tropic.Mag.plus _ _ _ _ q38 _
                                                       (Tropic.Mag.plus _ _ _ _ q49 _ q59) :); have q61 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q17 0 q12 11 rfl rfl) _ q60 (@Tropic.checked q4 q17 _ 11 rfl rfl) :);
                                                       have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q35 _ _ (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) (@ideal_mod p b a v w) q36 q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                       (Tropic.spot_intro q4 q17 1 q10 11 rfl rfl) _ _ q35 q1 q11 _ q62 (@Tropic.checked q4 q17 _ 11 rfl rfl) :); have q64 := (Tropic.Mag.joinOut _ _ _ _
                                                       (Tropic.Mag.joinOut _ _ _ _ q28 q34) q63 :); (Tropic.Mag.finish _ _ q64 :)
                                                     exact Classical.byContradiction q65)) * V.dim)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q10 := internalSpace Dyn
   let q11 := Space.hom q10 (Space.hom q10 (Flag.space C))
   let q23 := HPerm (Packet p.I)
   let q54 := fixed ℝ
   have q55 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q56 : Tropic.Kit := { K := NSA.Obj.El q54, field := instFieldHy, order := instLinearOrderHy, strict := q55 }
   let q57 := Q 503000000
   let q58 := Tropic.Step.zero q56
   have q60 := fun (q53 : Tropic.Good q56 false false q57) => @Iff.mp (0 < q57) (¬Tropic.Good q56 true true q57) (Tropic.Op.ltNot q56 q58 q57) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q56 q57 true q53)
   let q61 := Scale.v accuracy
   let q62 := Tropic.Step.one q56
   have q63 := Tropic.Step.cmp_link q56 q61 q57 q62 (@And.right _ _ (@QS_cmp _)) q60
   let q64 := Tropic.Step.cost q56 q61
   let q65 := Q 509999999
   let q66 := Tropic.fork q56 1 (Tropic.fork q56 0 (fun h => q64) fun h => q62) (Tropic.fork q56 2 (fun h => q61) fun h => q65)
   let q67 := Tropic.Step.cost q56 q65
   let q68 := Slack 600000000
   let q69 := Tropic.fork q56 4 (fun h => q67) fun h => q68
   have q70 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q71 := Tropic.Op.sub q56 2 q61
   let q72 := Tropic.fork q56 7 (fun h => 2) fun h => q71
   let q74 := Tropic.Mag.join q56 q57 q65
   let q75 := Tropic.Mag.join q56 q74 (Scale.v G)
   have q76 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q56 q75)
   have q78 := @Nat.le_of_ble_eq_true (Nat.succ 503000000) 509999999 rfl
   have q79 := @Iff.mp _ (¬Tropic.Cmp q56 q57 q65 q62) (@Iff.refl _) (Q_gap q78)
   let q80 := Tropic.Step.two q56
   have q87 := @Iff.mp _ (¬Tropic.Cmp q56 q65 q68 q62) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
   have q90 := fun (q88 : Tropic.Good q56 false false q68) => @Iff.mp (0 < q68) (¬Tropic.Good q56 true true q68) (Tropic.Op.ltNot q56 q58 q68) (@And.left _ _ (@Slack_growth _)) (Tropic.Step.of_zero q56 q68 true q88)
   have q91 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q56 q75)
   have q97 := fun (q95 : Tropic.Good q56 false false q64) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q95)
   have q110 := @Iff.mp _ (Tropic.Good q56 true true q71) (Tropic.Op.leSub q56 2 q61) (Scale.two_le (QS 503000000))
   let q163 := Space.hom q10 (Space.witness q10)
   let q201 := Space.hom q10 q163
   let q240 := Space.hom q10 q201
   let q279 := Space.hom q10 q240
   have q315 := fun (q280 : NSA.Obj.El Bit) (q281 : NSA.Obj.El Key) (q282 : NSA.Obj.El (Pad p)) (q283 : NSA.Obj.El (Pad p)) => have q285 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69
     (Tropic.fork q56 6 (fun h => ideal q280 q281 q282 q283) q72)) }) 1 q62 11 rfl rfl :); have q286 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.ofOne _ _ _ q285) :); have q287 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal q280 q281 q282 q283) q72)) }) 4 q67 11 rfl rfl :); have q288 := (Tropic.Mag.marked _ _ _ _ _ q287
     (Tropic.Mag.rightMark _ _ _ _ q76) :); have q289 := (Tropic.Mag.weak _ _ _ q80 _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q287 (Tropic.Step.cost_lb q56 q65) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :);
     have q290 := (Tropic.Mag.plus _ _ _ _ q286 _ (Tropic.Mag.plus _ _ _ _ q288 _ q289) :); have q291 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl) _ _
     (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) q79 q63 _ q290 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q292 := (Tropic.Mag.joinOut _ _ _ _ q291 (@Tropic.Mag.forceOut q56 _ q75 q65 q62 _ q285 q68 _
     (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ (@Tropic.Mag.weak q56 _ q75 _ q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q62 _ q285 (@tall _ qi1) q90 q91) (@Tropic.checked q56 _ _ 11 rfl rfl)) :);
     have q299 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal q280 q281 q282 q283) q72)) }) 0 q64 11 rfl rfl :); have q300 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal q280 q281 q282 q283) q72)) }) 2 q61 11 rfl rfl :); have q303 := (Tropic.Lin.ofZero _ _ true q62 _ (@Tropic.Lin.rzPlus q56 _ _
     (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q285 1 2 (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q300 _ _
     (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q306 := (fun (q302 : ¬Tropic.Promo q56 true q62 q61) => have q304 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (@Tropic.Lin.ofNotPromo q56 _ q62 _ q61 _ q300 q302) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (@Tropic.Lin.ofGood q56 _ _ q62 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q110) :); (Tropic.Lin.finish q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal q280 q281 q282 q283) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q285 (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8))
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q303 _ q304) 1 (@Tropic.checked q56 _ _ 11 rfl rfl) (Tropic.Step.pos_one q56) :) :); have q307 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q306) :);
     have q308 := (Tropic.Mag.weak _ _ _ _ _ _ q300 _ _ q285 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q80 _ _ q307 q63) (Tropic.Mag.leftMark _ _ _ _ q76) :); have q314 := (fun (q284 : ¬Scale.Mod G (ideal q280 q281 q282 q283)) =>
     have q293 := (Tropic.Step.cmp_z q56 (Scale.v G) (ideal q280 q281 q282 q283) q62 q284 :); have q298 := (fun (q294 : Tropic.Cmp q56 q80 q64 q62) => have q295 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ (@Tropic.Mag.plus q56 _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q285))) _ (@Tropic.Mag.weak q56 _ _ q80 q64 _
     (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) q62 _ q285 q294 q97 (Tropic.Mag.twoMark q56 (Scale.v G)))) (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q296 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q285 (@ideal_mod p q280 q281 q282 q283) q293 q295 :); have q297 := (Tropic.Mag.forceOut _ _ _ _ _ _ q285 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q284 q63 _ q296
     (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q297 :) :); have q301 := (Tropic.Mag.weak _ _ _ q80 _ _ q299 _ _ q300 (Tropic.Step.cost_ub _ _ q298) q97 (Tropic.Mag.twoMark q56 q75) :);
     have q309 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q285))) _ (Tropic.Mag.plus _ _ _ _ q301 _ q308) :); have q310 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q309 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q311 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q285 (@ideal_mod p q280 q281 q282 q283) q293 q310 :);
     have q312 := (Tropic.Mag.forceOut _ _ _ _ _ _ q285 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q284 q63 _ q311 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q292 q312) :) :);
     (Classical.byContradiction q314 :)
   let q318 := Space.hom q10 q279
   exact fun (q1 : Probe) => have q320 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q317 := (fun (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj))
     (q8 : (j : NSA.Obj.El q6.obj) → Sheet p (q4 (ieval q7 j))) (q9 : Plot q8) => have q278 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q6.obj)) (q14 : NSA.Obj.El q12.obj → NSA.Obj.El Bit) (q15 : Plot q14) => have q239 := (fun
     (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El Key) (q19 : Plot q18) => have q200 := (fun (q20 : Probe) (q21 : NSA.Obj.El (Arr q20.obj q16.obj)) (q22 : NSA.Obj.El q20.obj → NSA.Obj.El q23)
     (q24 : Plot q22) => have q162 := (fun (q25 : Probe) (q26 : NSA.Obj.El (Arr q25.obj q20.obj)) (q27 : NSA.Obj.El q25.obj → NSA.Obj.El (Pad p)) (q28 : Plot q27) => have q126 := (fun (q29 : Probe) (q30 : NSA.Obj.El (Arr q29.obj q25.obj))
     (q31 : NSA.Obj.El q29.obj → NSA.Obj.El (Pad p)) (q32 : Plot q31) => have q33 := (Plot.app (@legal_ieval_const q29.obj q25.obj q30 q29) (plot_id q29) :); have q34 := (Plot.app (@legal_ieval_const q25.obj q20.obj q26 q29) q33 :);
     have q35 := (Plot.app (@legal_ieval_const q20.obj q16.obj q21 q29) q34 :); have q36 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q29) q35 :); have q37 := (Plot.app (@legal_ieval_const q12.obj q6.obj q13 q29) q36 :);
     have q38 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q29) q37 :); have q39 := (Plot.app (@legal_report p _ qi1 k C q29) (Plot.app (Plot.asLegal q5 q29) q38) :); have q40 := (Plot.app q39 (Plot.app (Plot.asLegal q9 q29) q37) :);
     have q41 := (Plot.app q40 (Plot.app (Plot.asLegal q15 q29) q36) :); have q42 := (Plot.app q41 (Plot.app (Plot.asLegal q19 q29) q35) :); have q43 := (Plot.app q42 (Plot.app (Plot.asLegal q24 q29) q34) :); have q44 := (Plot.app q43
     (Plot.app (Plot.asLegal q28 q29) q33) :); have q45 := (Plot.app (@Scale.legal_sub G q29) (Plot.app q44 q32) :); have q46 := (Plot.app (@legal_ideal p q29) (Plot.app (Plot.asLegal q15 q29) q36) :); have q47 := (Plot.app q46 (Plot.app
     (Plot.asLegal q19 q29) q35) :); have q48 := (Plot.app q47 (Plot.app (Plot.asLegal q28 q29) q33) :); have q49 := (Plot.app (@Scale.legal_res' G q29) (Plot.app q48 q32) :);
     have q122 : (∀ (q50 : NSA.Obj.El q29.obj), Scale.Mod G (ideal (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 q50))))) (q18 (ieval q21 (ieval q26 (ieval q30 q50)))) (q27 (ieval q30 q50)) (q31 q50))) := (fun
     (q50 : NSA.Obj.El q29.obj) => let q52 := (ideal (q14 (ieval q17 (ieval q21 (ieval q26 (ieval q30 q50))))) (q18 (ieval q21 (ieval q26 (ieval q30 q50)))) (q27 (ieval q30 q50)) (q31 q50) :); have q73 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => q52) q72)) }) 4 q67 11 rfl rfl :); have q77 := (Tropic.Mag.marked _ _ _ _ _ q73 (Tropic.Mag.rightMark _ _ _ _ q76) :);
     have q81 := (Tropic.Mag.weak _ _ _ q80 _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q73 (Tropic.Step.cost_lb q56 q65) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :); have q82 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.ofOne q56 _ _ (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q77 _ q81) :); have q83 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => q52) q72)) }) 1 q62 11 rfl rfl :); have q84 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69
     (Tropic.fork q56 6 (fun h => q52) q72)) }) 3 q65 11 rfl rfl :); have q85 := (Tropic.checked q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => q52) q72)) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ q84 q79 q63 _ q82 q85 :);
     have q92 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) _ _ q83 (@tall _ qi1) q90 q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ q92
     (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q104 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => q52) q72)) }) 0 q64 11 rfl rfl :);
     have q105 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => q52) q72)) }) 2 q61 11 rfl rfl :); have q108 := (Tropic.Lin.ofZero _ _ true q62 _
     (@Tropic.Lin.rzPlus q56 _ _ (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q83 1 2 (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q105 _ _
     (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q109 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h =>
     q52) q72)) }) 8 q71 11 rfl rfl :); have q113 := (fun (q107 : ¬Tropic.Promo q56 true q62 q61) => have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q105 q107)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q62 _ _ _ q109 q110) :); (Tropic.Lin.finish q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h =>
     q52) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q83 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q108 _ q111) 1 (@Tropic.checked q56 _ _ 11 rfl rfl) (Tropic.Step.pos_one q56) :) :); have q114 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q113) :); have q115 := (Tropic.Mag.weak _ _ _ _ _ _ q105 _ _ q83 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q80 _ _ q114 q63) (Tropic.Mag.leftMark _ _ _ _ q76) :); have q121 := (fun
     (q51 : ¬Scale.Mod G q52) => have q103 := (fun (q94 : Tropic.Cmp q56 q80 q64 q62) => have q98 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ _ q83 q94 q97 (Tropic.Mag.twoMark q56 (Scale.v G)) :);
     have q99 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _ (@Tropic.Mag.ofOne q56 _ _ q83))) _ q98 :); have q100 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q99
     (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 q52 11 rfl rfl) _ _ q83 (@ideal_mod p _ _ _ _) (Tropic.Step.cmp_z q56 (Scale.v G) q52 q62 q51) q100 :);
     have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _ (@Tropic.spot_intro q56 _ 6 q52 11 rfl rfl) q51 q63 _ q101 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q102 :) :);
     have q106 := (Tropic.Mag.weak _ _ _ q80 _ _ q104 _ _ q105 (Tropic.Step.cost_ub _ _ q103) q97 (Tropic.Mag.twoMark q56 q75) :); have q116 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _ (@Tropic.Mag.negUnit q56 _ _
     (@Tropic.Mag.ofOne q56 _ _ q83))) _ (Tropic.Mag.plus _ _ _ _ q106 _ q115) :); have q117 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q116 (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q118 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 q52 11 rfl rfl) _ _ q83 (@ideal_mod p _ _ _ _) (Tropic.Step.cmp_z q56 (Scale.v G) q52 q62 q51) q117 :); have q119 := (Tropic.Mag.forceOut _ _ _ _ _ _ q83 _ _
     (@Tropic.spot_intro q56 _ 6 q52 11 rfl rfl) q51 q63 _ q118 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q120 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q93) q119 :); (Tropic.Mag.finish _ _ q120 :) :);
     (Classical.byContradiction q121 :) :); have q123 := (@Plot.app _ _ _ _ _ _ _ _ q49 q122 (@plot_proof q29 _ q122) :); have q124 := (Plot.app (@legal_dim G k C q29) (Plot.app (Plot.asLegal q5 q29) q38) :); have q125 := (Plot.app
     (Plot.app (@Scale.legal_mul G q29) q123) q124 :); (Plot.app q45 q125 :) :); have q160 := (fun (q127 : NSA.Obj.El q25.obj) (q128 : NSA.Obj.El (Pad p)) => have q130 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128) q72)) }) 1 q62 11 rfl rfl :);
     have q131 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.ofOne _ _ _ q130) :); have q132 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17
     (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128) q72)) }) 4 q67 11 rfl rfl :); have q133 := (Tropic.Mag.marked _ _ _ _ _ q132 (Tropic.Mag.rightMark _ _ _ _ q76) :);
     have q134 := (Tropic.Mag.weak _ _ _ q80 _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q132 (Tropic.Step.cost_lb q56 q65) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :);
     have q135 := (Tropic.Mag.plus _ _ _ _ q131 _ (Tropic.Mag.plus _ _ _ _ q133 _ q134) :); have q136 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl) _ _
     (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) q79 q63 _ q135 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q137 := (Tropic.Mag.joinOut _ _ _ _ q136 (@Tropic.Mag.forceOut q56 _ q75 q65 q62 _ q130 q68 _
     (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ (@Tropic.Mag.weak q56 _ q75 _ q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q62 _ q130 (@tall _ qi1) q90 q91) (@Tropic.checked q56 _ _ 11 rfl rfl)) :);
     have q138 := (@ideal_mod p (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128 :); have q144 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69
     (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128) q72)) }) 0 q64 11 rfl rfl :); have q145 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128) q72)) }) 2 q61 11 rfl rfl :);
     have q148 := (Tropic.Lin.ofZero _ _ true q62 _ (@Tropic.Lin.rzPlus q56 _ _ (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q130 1 2 (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _
     (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q145 _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q151 := (fun (q147 : ¬Tropic.Promo q56 true q62 q61) => have q149 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q56 _ q62 _ q61 _ q145 q147) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (@Tropic.Lin.ofGood q56 _ _ q62 _ q71 _
     (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q110) :); (Tropic.Lin.finish q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18
     (ieval q21 (ieval q26 q127))) (q27 q127) q128) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q130 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q149) 1 (@Tropic.checked q56 _ _ 11 rfl rfl)
     (Tropic.Step.pos_one q56) :) :); have q152 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q151) :); have q153 := (Tropic.Mag.weak _ _ _ _ _ _ q145 _ _ q130 (@And.left _ _ (@QS_cmp _))
     (Tropic.Step.cmp_link _ q80 _ _ q152 q63) (Tropic.Mag.leftMark _ _ _ _ q76) :); have q159 := (fun (q129 : ¬Scale.Mod G (ideal (q14 (ieval q17 (ieval q21 (ieval q26 q127)))) (q18 (ieval q21 (ieval q26 q127))) (q27 q127) q128)) =>
     have q143 := (fun (q139 : Tropic.Cmp q56 q80 q64 q62) => have q140 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ (@Tropic.Mag.plus q56 _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _
     (Tropic.Mag.ofOne _ _ _ q130))) _ (@Tropic.Mag.weak q56 _ _ q80 q64 _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) q62 _ q130 q139 q97 (Tropic.Mag.twoMark q56 (Scale.v G)))) (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q141 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q130 q138 (@Tropic.Step.cmp_z q56 _ _ q62 q129) q140 :); have q142 := (Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q129 q63 _ q141 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q142 :) :); have q146 := (Tropic.Mag.weak _ _ _ q80 _ _ q144 _ _ q145 (Tropic.Step.cost_ub _ _ q143) q97
     (Tropic.Mag.twoMark q56 q75) :); have q154 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q130))) _ (Tropic.Mag.plus _ _ _ _ q146 _ q153) :);
     have q155 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q154 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q156 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q130 q138
     (@Tropic.Step.cmp_z q56 _ _ q62 q129) q155 :); have q157 := (Tropic.Mag.forceOut _ _ _ _ _ _ q130 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q129 q63 _ q156 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q137 q157) :) :); (Classical.byContradiction q159 :) :); (@plot_fun q25 (fun i => NSA.Obj.El (Pad p)) (fun i x => Scale.R G) q10 (Space.witness q10) (fun i => instLawElInternalSpaceDyn (Pad p)) (fun i x =>
     Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => report (q8 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))) (q14 (ieval q17 (ieval q21 (ieval q26 i)))) (q18 (ieval q21 (ieval q26 i))) (q22 (ieval q26 i)) (q27 i) w - Scale.res' G
     (ideal (q14 (ieval q17 (ieval q21 (ieval q26 i)))) (q18 (ieval q21 (ieval q26 i))) (q27 i) w) (q160 i w) * dim (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q21 (ieval q26 i))))))) q126 :) :); have q198 := (fun (q164 : NSA.Obj.El q20.obj)
     (q165 : NSA.Obj.El (Pad p)) (q166 : NSA.Obj.El (Pad p)) => have q168 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 q164)))
     (q18 (ieval q21 q164)) q165 q166) q72)) }) 1 q62 11 rfl rfl :); have q169 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.ofOne _ _ _ q168) :); have q170 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 q164))) (q18 (ieval q21 q164)) q165 q166) q72)) }) 4 q67 11 rfl rfl :);
     have q171 := (Tropic.Mag.marked _ _ _ _ _ q170 (Tropic.Mag.rightMark _ _ _ _ q76) :); have q172 := (Tropic.Mag.weak _ _ _ q80 _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q170 (Tropic.Step.cost_lb q56 q65)
     (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :); have q173 := (Tropic.Mag.plus _ _ _ _ q169 _ (Tropic.Mag.plus _ _ _ _ q171 _ q172) :); have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl) _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) q79 q63 _ q173 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q175 := (Tropic.Mag.joinOut _ _ _ _ q174
     (@Tropic.Mag.forceOut q56 _ q75 q65 q62 _ q168 q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ (@Tropic.Mag.weak q56 _ q75 _ q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q62 _ q168 (@tall _ qi1) q90 q91)
     (@Tropic.checked q56 _ _ 11 rfl rfl)) :); have q176 := (@ideal_mod p (q14 (ieval q17 (ieval q21 q164))) (q18 (ieval q21 q164)) q165 q166 :); have q182 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 q164))) (q18 (ieval q21 q164)) q165 q166) q72)) }) 0 q64 11 rfl rfl :);
     have q183 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 (ieval q21 q164))) (q18
     (ieval q21 q164)) q165 q166) q72)) }) 2 q61 11 rfl rfl :); have q186 := (Tropic.Lin.ofZero _ _ true q62 _ (@Tropic.Lin.rzPlus q56 _ _ (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q168 1 2
     (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q183 _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q189 := (fun
     (q185 : ¬Tropic.Promo q56 true q62 q61) => have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q56 _ q62 _ q61 _ q183 q185) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8))) (@Tropic.Lin.ofGood q56 _ _ q62 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q110) :); (Tropic.Lin.finish q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal
     (q14 (ieval q17 (ieval q21 q164))) (q18 (ieval q21 q164)) q165 q166) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q168 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q186 _ q187) 1 (@Tropic.checked q56 _ _ 11 rfl rfl)
     (Tropic.Step.pos_one q56) :) :); have q190 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q189) :); have q191 := (Tropic.Mag.weak _ _ _ _ _ _ q183 _ _ q168 (@And.left _ _ (@QS_cmp _))
     (Tropic.Step.cmp_link _ q80 _ _ q190 q63) (Tropic.Mag.leftMark _ _ _ _ q76) :); have q197 := (fun (q167 : ¬Scale.Mod G (ideal (q14 (ieval q17 (ieval q21 q164))) (q18 (ieval q21 q164)) q165 q166)) => have q181 := (fun
     (q177 : Tropic.Cmp q56 q80 q64 q62) => have q178 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ (@Tropic.Mag.plus q56 _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _
     (Tropic.Mag.ofOne _ _ _ q168))) _ (@Tropic.Mag.weak q56 _ _ q80 q64 _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) q62 _ q168 q177 q97 (Tropic.Mag.twoMark q56 (Scale.v G)))) (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q179 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q168 q176 (@Tropic.Step.cmp_z q56 _ _ q62 q167) q178 :); have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ q168 _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q167 q63 _ q179 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q180 :) :); have q184 := (Tropic.Mag.weak _ _ _ q80 _ _ q182 _ _ q183 (Tropic.Step.cost_ub _ _ q181) q97
     (Tropic.Mag.twoMark q56 q75) :); have q192 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q168))) _ (Tropic.Mag.plus _ _ _ _ q184 _ q191) :);
     have q193 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q192 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q194 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q168 q176
     (@Tropic.Step.cmp_z q56 _ _ q62 q167) q193 :); have q195 := (Tropic.Mag.forceOut _ _ _ _ _ _ q168 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q167 q63 _ q194 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q175 q195) :) :); (Classical.byContradiction q197 :) :); (@plot_fun q20 (fun i => NSA.Obj.El (Pad p)) (fun i x => NSA.Obj.El (Pad p) → Scale.R G) q10 q163 (fun i => instLawElInternalSpaceDyn (Pad p))
     (fun i x => instLawForallHom) (fun i v w => report (q8 (ieval q13 (ieval q17 (ieval q21 i)))) (q14 (ieval q17 (ieval q21 i))) (q18 (ieval q21 i)) (q22 i) v w - Scale.res' G (ideal (q14 (ieval q17 (ieval q21 i))) (q18
     (ieval q21 i)) v w) (q198 i v w) * dim (q4 (ieval q7 (ieval q13 (ieval q17 (ieval q21 i)))))) q162 :) :); have q237 := (fun (q202 : NSA.Obj.El q16.obj) (q203 : NSA.Obj.El (Pad p)) (q204 : NSA.Obj.El (Pad p)) =>
     have q206 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 q202)) (q18 q202) q203 q204) q72)) }) 1 q62 11 rfl rfl :);
     have q207 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.ofOne _ _ _ q206) :); have q208 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14
     (ieval q17 q202)) (q18 q202) q203 q204) q72)) }) 4 q67 11 rfl rfl :); have q209 := (Tropic.Mag.marked _ _ _ _ _ q208 (Tropic.Mag.rightMark _ _ _ _ q76) :); have q210 := (Tropic.Mag.weak _ _ _ q80 _ _
     (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q208 (Tropic.Step.cost_lb q56 q65) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :); have q211 := (Tropic.Mag.plus _ _ _ _ q207 _ (Tropic.Mag.plus _ _ _ _ q209 _ q210) :);
     have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl) _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) q79 q63 _ q211 (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q213 := (Tropic.Mag.joinOut _ _ _ _ q212 (@Tropic.Mag.forceOut q56 _ q75 q65 q62 _ q206 q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ (@Tropic.Mag.weak q56 _ q75 _ q68 _
     (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q62 _ q206 (@tall _ qi1) q90 q91) (@Tropic.checked q56 _ _ 11 rfl rfl)) :); have q214 := (@ideal_mod p (q14 (ieval q17 q202)) (q18 q202) q203 q204 :); have q221 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 q202)) (q18 q202) q203 q204) q72)) }) 0 q64 11 rfl rfl :); have q222 := (Tropic.spot_intro q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 q202)) (q18 q202) q203 q204) q72)) }) 2 q61 11 rfl rfl :); have q225 := (Tropic.Lin.ofZero _ _ true q62 _
     (@Tropic.Lin.rzPlus q56 _ _ (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q206 1 2 (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q222 _ _
     (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q228 := (fun (q224 : ¬Tropic.Promo q56 true q62 q61) => have q226 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))
     (@Tropic.Lin.ofNotPromo q56 _ q62 _ q61 _ q222 q224) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))) (@Tropic.Lin.ofGood q56 _ _ q62 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q110) :); (Tropic.Lin.finish q56
     ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 (ieval q17 q202)) (q18 q202) q203 q204) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q206 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8)))))
     (Tropic.Lin.plus _ _ _ _ _ q225 _ q226) 1 (@Tropic.checked q56 _ _ 11 rfl rfl) (Tropic.Step.pos_one q56) :) :); have q229 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q228) :);
     have q230 := (Tropic.Mag.weak _ _ _ _ _ _ q222 _ _ q206 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q80 _ _ q229 q63) (Tropic.Mag.leftMark _ _ _ _ q76) :); have q236 := (fun (q205 : ¬Scale.Mod G (ideal (q14 (ieval q17 q202))
     (q18 q202) q203 q204)) => have q215 := (Tropic.Step.cmp_z q56 (Scale.v G) (ideal (q14 (ieval q17 q202)) (q18 q202) q203 q204) q62 q205 :); have q220 := (fun (q216 : Tropic.Cmp q56 q80 q64 q62) =>
     have q217 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ (@Tropic.Mag.plus q56 _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q206))) _
     (@Tropic.Mag.weak q56 _ _ q80 q64 _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) q62 _ q206 q216 q97 (Tropic.Mag.twoMark q56 (Scale.v G)))) (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q218 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q206 q214 q215 q217 :); have q219 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q205 q63 _ q218 (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     (Tropic.Mag.finish _ _ q219 :) :); have q223 := (Tropic.Mag.weak _ _ _ q80 _ _ q221 _ _ q222 (Tropic.Step.cost_ub _ _ q220) q97 (Tropic.Mag.twoMark q56 q75) :); have q231 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _
     (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q206))) _ (Tropic.Mag.plus _ _ _ _ q223 _ q230) :); have q232 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q231
     (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q233 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q206 q214 q215 q232 :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ q206 _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q205 q63 _ q233 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q213 q234) :) :); (Classical.byContradiction q236 :) :); (@plot_fun q16 (fun i =>
     NSA.Obj.El q23) (fun i x => NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q10 q201 (fun i => instLawElInternalSpaceDyn q23) (fun i x => instLawForallHom) (fun i g v w => report (q8 (ieval q13 (ieval q17 i))) (q14 (ieval q17 i))
     (q18 i) g v w - Scale.res' G (ideal (q14 (ieval q17 i)) (q18 i) v w) (q237 i v w) * dim (q4 (ieval q7 (ieval q13 (ieval q17 i))))) q200 :) :); have q276 := (fun (q241 : NSA.Obj.El q12.obj) (q242 : NSA.Obj.El Key) (q243 : NSA.Obj.El
     (Pad p)) (q244 : NSA.Obj.El (Pad p)) => have q246 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal (q14 q241) q242 q243 q244) q72)) }) 1 q62 11 rfl rfl :);
     have q247 := (Tropic.Mag.ofUnit _ _ q75 _ (Tropic.Mag.ofOne _ _ _ q246) :); have q248 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal
     (q14 q241) q242 q243 q244) q72)) }) 4 q67 11 rfl rfl :); have q249 := (Tropic.Mag.marked _ _ _ _ _ q248 (Tropic.Mag.rightMark _ _ _ _ q76) :); have q250 := (Tropic.Mag.weak _ _ _ q80 _ _
     (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) _ _ q248 (Tropic.Step.cost_lb q56 q65) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q56 q75) :); have q251 := (Tropic.Mag.plus _ _ _ _ q247 _ (Tropic.Mag.plus _ _ _ _ q249 _ q250) :);
     have q252 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 1 q62 11 rfl rfl) _ _ (@Tropic.spot_intro q56 _ 3 q65 11 rfl rfl) q79 q63 _ q251 (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q253 := (Tropic.Mag.joinOut _ _ _ _ q252 (@Tropic.Mag.forceOut q56 _ q75 q65 q62 _ q246 q68 _ (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q87 q63 _ (@Tropic.Mag.weak q56 _ q75 _ q68 _
     (@Tropic.spot_intro q56 _ 5 q68 11 rfl rfl) q62 _ q246 (@tall _ qi1) q90 q91) (@Tropic.checked q56 _ _ 11 rfl rfl)) :); have q260 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69
     (Tropic.fork q56 6 (fun h => ideal (q14 q241) q242 q243 q244) q72)) }) 0 q64 11 rfl rfl :); have q261 := (Tropic.spot_intro q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal
     (q14 q241) q242 q243 q244) q72)) }) 2 q61 11 rfl rfl :); have q264 := (Tropic.Lin.ofZero _ _ true q62 _ (@Tropic.Lin.rzPlus q56 _ _ (@Tropic.Lin.rscale q56 _ _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) q62 _ q246 1 2
     (@Tropic.Op.castRow q56 2)) _ (@Tropic.Lin.radd q56 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q61 _ q261 _ _ (@Tropic.spot_intro q56 _ 7 _ 11 rfl rfl) (@Tropic.Op.subRow q56 _ q61))) :); have q267 := (fun
     (q263 : ¬Tropic.Promo q56 true q62 q61) => have q265 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (@Tropic.Lin.ofNotPromo q56 _ q62 _ q61 _ q261 q263) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 8))) (@Tropic.Lin.ofGood q56 _ _ q62 _ q71 _ (@Tropic.spot_intro q56 _ 8 q71 11 rfl rfl) q110) :); (Tropic.Lin.finish q56 ({ base := 11, env := Tropic.fork q56 3 q66 (Tropic.fork q56 5 q69 (Tropic.fork q56 6 (fun h => ideal
     (q14 q241) q242 q243 q244) q72)) }) true q62 true (Tropic.Pack.spot (Nat.pow 11 1)) q246 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q264 _ q265) 1 (@Tropic.checked q56 _ _ 11 rfl rfl) (Tropic.Step.pos_one q56) :) :);
     have q268 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q267) :); have q269 := (Tropic.Mag.weak _ _ _ _ _ _ q261 _ _ q246 (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_link _ q80 _ _ q268 q63)
     (Tropic.Mag.leftMark _ _ _ _ q76) :); have q275 := (fun (q245 : ¬Scale.Mod G (ideal (q14 q241) q242 q243 q244)) => have q254 := (Tropic.Step.cmp_z q56 (Scale.v G) (ideal (q14 q241) q242 q243 q244) q62 q245 :); have q259 := (fun
     (q255 : Tropic.Cmp q56 q80 q64 q62) => have q256 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ (@Tropic.Mag.plus q56 _ _ _ (@Tropic.Mag.ofUnit q56 _ _ _ (@Tropic.Mag.negUnit q56 _ _
     (Tropic.Mag.ofOne _ _ _ q246))) _ (@Tropic.Mag.weak q56 _ _ q80 q64 _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) q62 _ q246 q255 q97 (Tropic.Mag.twoMark q56 (Scale.v G)))) (@Tropic.checked q56 _ _ 11 rfl rfl) :);
     have q257 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q246 (@ideal_mod p (q14 q241) q242 q243 q244) q254 q256 :); have q258 := (Tropic.Mag.forceOut _ _ _ _ _ _ q246 _ _
     (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q245 q63 _ q257 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q258 :) :); have q262 := (Tropic.Mag.weak _ _ _ q80 _ _ q260 _ _ q261 (Tropic.Step.cost_ub _ _ q259) q97
     (Tropic.Mag.twoMark q56 q75) :); have q270 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q56 _ q75 _ (@Tropic.Mag.negUnit q56 _ _ (Tropic.Mag.ofOne _ _ _ q246))) _ (Tropic.Mag.plus _ _ _ _ q262 _ q269) :);
     have q271 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q56 _ 0 q64 11 rfl rfl) _ q270 (@Tropic.checked q56 _ _ 11 rfl rfl) :); have q272 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) _ _ q246
     (@ideal_mod p (q14 q241) q242 q243 q244) q254 q271 :); have q273 := (Tropic.Mag.forceOut _ _ _ _ _ _ q246 _ _ (@Tropic.spot_intro q56 _ 6 _ 11 rfl rfl) q245 q63 _ q272 (@Tropic.checked q56 _ _ 11 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q253 q273) :) :); (Classical.byContradiction q275 :) :); (@plot_fun q12 (fun i => NSA.Obj.El Key) (fun i x => NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q10 q240 (fun i =>
     instLawElInternalSpaceDyn Key) (fun i x => instLawForallHom) (fun i a g v w => report (q8 (ieval q13 i)) (q14 i) a g v w - Scale.res' G (ideal (q14 i) a v w) (q276 i a v w) * dim (q4 (ieval q7 (ieval q13 i)))) q239 :) :); (@plot_fun q6
     (fun i => NSA.Obj.El Bit) (fun i x => NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) q10 q279 (fun i => instLawElInternalSpaceDyn Bit) (fun i x => instLawForallHom) (fun i b a g v w => report
     (q8 i) b a g v w - Scale.res' G (ideal b a v w) (q315 b a v w) * dim (q4 (ieval q7 i))) q278 :) :); (@plot_fun q2 (fun i => Sheet p (q4 i)) (fun i x => NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El
     (Pad p) → Scale.R G) q11 q318 (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun i X b a g v w => report X b a g v w - Scale.res' G (ideal b a v w) (q315 b a v w) * dim (q4 i)) q317 :) :);
     (@plot_fun q1 (fun i => HX.Obj C) (fun i x => Sheet p x → NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El q23 → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
        (Space.prod.{2, 2} (@zoneSpace G k C) (@zoneSpace G k C))) (Space.hom q11 q318) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom) (fun i {V} X b a g v w => report X b a g v w - Scale.res' G
        (ideal b a v w) (q315 b a v w) * dim V) q320 :))

open Classical in
/-- Penalty for single trial. Penalize absolute defect on permitted tests only. -/
def charge (X : Sheet p V) (b : Bit) (a : Key) (g : HPerm (Packet p.I)) (v w : Pad p) :=
  (G.res price) *
    (if permitted p.menu b g (play v) (play w) then |defect X b a g v w| else 0) - V.dim

set_option maxHeartbeats 4000000 in
theorem legal_permitted : Legal (@permitted I _) := by
  suffices h : ∀ (I_1 : Probe) (x : NSA.Obj.El ↑I_1 → NSA.Obj.El (Menu I)), Plot x → ∀ (x_1 : NSA.Obj.El ↑I_1 → NSA.Obj.El Bit), Plot x_1 → ∀ (x_2 : NSA.Obj.El ↑I_1 → NSA.Obj.El (HPerm
    (Packet I))), Plot x_2 → ∀ (x_3 : NSA.Obj.El ↑I_1 → NSA.Obj.El (Temp I)), Plot x_3 → ∀ (x_4 : NSA.Obj.El ↑I_1 → NSA.Obj.El (Temp I)), Plot x_4 → Plot fun i => permitted (x i) (x_1 i) (x_2 i) (x_3 i) (x_4 i) from fun I_1 => plot_fun
    fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 => plot_fun fun J_4 r_3 x_4 a_4 => h J_4 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (Plot.reindex (Plot.reindex
    (Plot.reindex (Plot.reindex a r) r_1) r_2) r_3) (fun j => x_1 (ieval r_1 (ieval r_2 (ieval r_3 j)))) (Plot.reindex (Plot.reindex (Plot.reindex a_1 r_1) r_2) r_3) (fun j => x_2 (ieval r_2 (ieval r_3 j))) (Plot.reindex
    (Plot.reindex a_2 r_2) r_3) (fun j => x_3 (ieval r_3 j)) (Plot.reindex a_3 r_3) x_4 a_4
  refine fun J menu hm b hb g hg v hv w hw => (?_ : Plot fun i => permitted (menu i) (b i) (g i) (v i) (w i))
  obtain ⟨menu,rfl⟩ := hm.internal
  obtain ⟨b,rfl⟩ := hb.internal
  obtain ⟨g,rfl⟩ := hg.internal
  obtain ⟨v,rfl⟩ := hv.internal
  obtain ⟨w,rfl⟩ := hw.internal
  rw [plot_prop,IsPredicate]
  unfold permitted Preserves
  (suffices q0 : ∀ (capture : Type 3), ∀ (x25 : capture → Bool), ∀ {x26 : Type}, ∀ (x27 : capture → (x26 → Bool) ≃ (x26 → Bool)), ∀ (x28 : capture → x26 → ℝ), ∀ (x29 : capture → x26 → ℝ), ∀ (x30 : capture → Finset
     ((x26 → Bool) ≃ (x26 → Bool))), ∀ [x31 : Finite x26], @Exists (capture → Prop) (fun (q : capture → Prop) => ∀ (a : capture), @Iff (@Or (x25 a = false ∧ x27 a = Equiv.refl (x26 → Bool)) (@And (¬x25 a = false) (@Or
     (∃ f, x27 a = Equiv.arrowCongr f (Equiv.refl Bool) ∧ x28 a = fun i => x29 a (DFunLike.coe (Equiv.symm f) i)) (@And (x27 a ∈ x30 a) (@And (x28 a = x29 a) (@Exists (Finset x26) (fun (s : Finset x26) => @Or (@And (@Eq (x26 → ℝ) (x28 a)
     (fun (i : x26) => @ite ℝ (i ∈ s) (@Finset.decidableMem x26 (fun a b => Classical.propDecidable (a = b)) i s) 1 0)) (∀ (x y : x26 → Bool), (∀ u ∈ s, DFunLike.coe (x27 a) x u = DFunLike.coe (x27 a) y u) ↔ ∀ u ∈ s, x u = y u)) (@And (@Eq
     (x26 → ℝ) (x28 a) (fun (i : x26) => @ite ℝ (i ∈ s) (@Finset.decidableMem x26 (fun a b => Classical.propDecidable (a = b)) i s) (-1) 0)) (∀ (x : x26 → Bool), ∀ (y : x26 → Bool), @Iff (∀ (u : x26), (@Membership.mem x26 (Finset x26) _
     (@Set.Finite.toFinset x26 ((SetLike.coe s)ᶜ) (oppSet._proof_1 ⟨⟨⟨PUnit.unit, x26⟩, s⟩, x31⟩)) u) → DFunLike.coe (x27 a) x u = DFunLike.coe (x27 a) y u) (∀ (u : x26), (@Membership.mem x26 (Finset x26) _ (@Set.Finite.toFinset x26
     ((SetLike.coe s)ᶜ) (oppSet._proof_1 ⟨⟨⟨PUnit.unit, x26⟩, s⟩, x31⟩)) u) → x u = y u)))))))))) (q a)) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q5 := GermKit.U.standard Type
      let q14 := Packet I
      let q21 := HPerm q14
      let q27 := Arr J.obj q21
      let q37 := Arr J.obj (Temp I)
      let q152 := HFinset I
      have q356 := fun (q1 : ShelfModel.Stage) => have q354 := (fun (q2 : ShelfModel.Sample → Type 3) (q3 : Rep q1 J.obj q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q4 (@Transfer.tr_std q1 Type Bool) :); have q7 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 → ρ.2) _ _ q6 :); have q352 := (fun (q8 : Reidx q1) (q9 : (i : ShelfModel.Sample) → q2 (q8.run i) → Bool) (q10 : Rep q8.stage b q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard
        (Type 3)) _ J.obj _ (fun i => q2 (q8.run i)) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx q3 q8) :); have q350 := (fun (q11 : ShelfModel.Sample → Type) (q12 : Rep q8.stage I q11) => have q15 := (Transfer.Prog.models_push _
        (fun ρ => Type) q5 _ I _ q11 (@Transfer.Prog.models_empty q8.stage) q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q15 (@Transfer.tr_std q8.stage Type Bool) :);
        have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 i → Bool) (@Transfer.Prog.models_empty q8.stage) q17 :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 i → Bool) q18 q17 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q19 :); have q22 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ q21 _ (fun i => (q11 i → Bool) ≃ (q11 i → Bool)) q13 q20 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q349 := (fun (q24 : Reidx q8.stage) (q25 : (i : ShelfModel.Sample) → q2
        (q8.run (q24.run i)) → (q11 (q24.run i) → Bool) ≃ (q11 (q24.run i) → Bool)) (q26 : Rep q24.stage g q25) => have q28 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run
        (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q3 q8) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run i)) (@Transfer.Prog.models_empty q24.stage)
        (Rep.reidx q12 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q29 (@Transfer.tr_std q24.stage Type ℝ) :); have q31 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q30 :);
        have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Temp I) _ (fun i => q11 (q24.run i) → ℝ) q28 q31 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q32 :); have q348 := (fun
        (q34 : Reidx q24.stage) (q35 : (i : ShelfModel.Sample) → q2 (q8.run (q24.run (q34.run i))) → q11 (q24.run (q34.run i)) → ℝ) (q36 : Rep q34.stage v q35) => have q38 := (Transfer.Prog.models_push _ (fun ρ => Type 3)
        (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run i)))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q24) q34) :); have q39 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ I _ (fun i => q11 (q24.run (q34.run i))) (@Transfer.Prog.models_empty q34.stage) (Rep.reidx (Rep.reidx q12 q24) q34) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q39
        (@Transfer.tr_std q34.stage Type ℝ) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q40 :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Temp I) _ (fun i => q11 (q24.run
        (q34.run i)) → ℝ) q38 q41 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q42 :); have q347 := (fun (q44 : Reidx q34.stage) (q45 : (i : ShelfModel.Sample) → q2 (q8.run (q24.run (q34.run (q44.run i)))) → q11
        (q24.run (q34.run (q44.run i))) → ℝ) (q46 : Rep q44.stage w q45) => have q47 := (Rep.reidx (Rep.reidx (Rep.reidx q12 q24) q34) q44 :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run
        (q44.run i)))) (@Transfer.Prog.models_empty q44.stage) q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q48 (@Transfer.tr_std q44.stage Type Bool) :);
        have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run i))) → Bool)
        (@Transfer.Prog.models_empty q44.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run i))) → Bool) q51 q50 :); have q53 := (Transfer.Prog.rep_readType _
        (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11 (q24.run (q34.run (q44.run i))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run i))) → Bool))
        (@Transfer.Prog.models_empty q44.stage) q53 :); have q55 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q54 :); have q56 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q8) q24) q34) q44 :);
        have q57 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run i))))) (@Transfer.Prog.models_empty q44.stage) q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Menu I) _ (fun i => Finset ((q11 (q24.run (q34.run (q44.run i))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run i))) → Bool))) q57 q55 :);
        have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q58 :); have q345 := (fun (q60 : Reidx q44.stage) (q61 : (i : ShelfModel.Sample) → q2 (q8.run (q24.run (q34.run (q44.run (q60.run i))))) → Finset ((q11 (q24.run
        (q34.run (q44.run (q60.run i)))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run i)))) → Bool))) (q62 : Rep q60.stage menu q61) => have q63 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q5 _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q5 _ I _ q47 q60))) :); have q80 := (Rep.reidx (@Rep.reidx _ _ _ b _ (@Rep.reidx _ _ _ b _
        (@Rep.reidx _ _ _ b q9 q10 q24) q34) q44) q60 :); have q344 := (fun (q64 : Reidx q60.stage) (q65 : ∀ (i : ShelfModel.Sample), Finite (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))))) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run i))))))) (@Transfer.Prog.models_empty q64.stage)
        (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ q56 q60) q64) :); have q67 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q66 (@Transfer.tr_std q64.stage Type Prop) :);
        have q68 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q67 :); have q94 := (Rep.reidx (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g q25 q26 q34) q44) q60) q64 :); have q336 := (fun
        (q69 : NSA.Obj.El (IPred J.obj)) (q70 : Reidx q64.stage) (q71 : (i : ShelfModel.Sample) → q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))) → Prop) (q72 : Rep q70.stage q69 q71) => have q118 := (Rep.reidx
        (@Rep.reidx _ q37 _ v _ (@Rep.reidx _ q37 _ v _ (@Rep.reidx _ q37 _ v q35 q36 q44) q60) q64) q70 :); have q334 := (fun (q73 : NSA.Obj.El J.obj) (q74 : Reidx q70.stage) (q75 : (i : ShelfModel.Sample) → q2 (q8.run (q24.run (q34.run
        (q44.run (q60.run (q64.run (q70.run (q74.run i))))))))) (q76 : Rep q74.stage q73 q75) => have q77 := (Rep.reidx (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ q56 q60) q64) q70) q74 :);
        have q78 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))))
        (@Transfer.Prog.models_empty q74.stage) q77 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q78 (@Transfer.tr_std q74.stage Type Bool) :); have q81 := (Rep.reidx (Rep.reidx
        (Rep.reidx q80 q64) q70) q74 :); have q82 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J.obj Bit) _ b _ (fun i => q9 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) q79 q81 :);
        have q83 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ q75 q82 q76 :); have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj Bit b q73) _ q83 :); have q85 := (Transfer.tr_eq _ _
        (ieval b q73) off _ _ q84 (@Transfer.tr_std q74.stage Bool false) :); have q86 := (Rep.reidx (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q47 q60) q64) q70) q74 :); have q87 := (Transfer.Prog.models_push _
        (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) (@Transfer.Prog.models_empty q74.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _
        (fun i => Bool) q87 (@Transfer.tr_std q74.stage Type Bool) :); have q89 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q88 :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) (@Transfer.Prog.models_empty q74.stage) q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) q90 q89 :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q91 :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool)) q78 q92 :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q27 _ g _ (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) q93 (Rep.reidx (Rep.reidx q94 q70) q74) :); have q96 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J.obj _ q73 _ q75 q95 q76 :); have q97 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj q21 g q73) _ q96 :); have q98 := (Transfer.Prog.rep_read _ _ _ _ _ (@instOneElHPerm._proof_1 q14) _ q90 :);
        let q99 := (ieval g q73 :); have q100 := (Transfer.tr_and _ _ _ _ q85 (Transfer.tr_eq _ _ q99 _ _ _ q97 q98) :); have q122 := (Rep.reidx (@Rep.reidx _ q37 _ w _ (@Rep.reidx _ q37 _ w _
        (@Rep.reidx _ q37 _ w q45 q46 q60) q64) q70) q74 :); have q131 := (fun (q101 : NSA.Obj.El (HPerm I)) (q102 : Reidx q74.stage) (q103 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q102.run i)))))))) ≃ q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i))))))))) (q104 : Rep q102.stage q101 q103) => have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i))))))))) (@Transfer.Prog.models_empty q102.stage) (@Rep.reidx _ q5 _ I _ q86 q102) :); have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _
        (fun i => Bool) q105 (@Transfer.tr_std q102.stage Type Bool) :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i)))))))) → Bool) (@Transfer.Prog.models_empty q102.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i)))))))) → Bool) q108 q107 :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ =>
        Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i)))))))))) (@Transfer.Prog.models_empty q102.stage)
        (@Rep.reidx _ _ _ J.obj _ q77 q102) :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i)))))))) → Bool) ≃ (q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i)))))))) → Bool)) q111 q110 :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ g _ (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run (q102.run i)))))))) q112 (@Rep.reidx _ q27 _ g _ (Rep.reidx (Rep.reidx q94 q70) q74) q102) :); have q114 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q102.run i)) q113
        (@Rep.reidx _ _ _ q73 q75 q76 q102) :); have q115 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj q21 g q73) _ q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@sew._proof_1 I q101) _
        (@Transfer.Prog.models_push _ _ _ _ _ q101 _ q103 q105 q104) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Temp I) _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q102.run i)))))))) → ℝ) q111 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q105 (@Transfer.tr_std _ Type ℝ))) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ v _
        (fun i => q35 (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i))))))) q117 (Rep.reidx (Rep.reidx q118 q74) q102) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q102.run i)) q119
        (@Rep.reidx _ _ _ q73 q75 q76 q102) :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Temp I) v q73) _ q120 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ w _ (fun i => q45
        (q60.run (q64.run (q70.run (q74.run (q102.run i)))))) q117 (Rep.reidx q122 q102) :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q102.run i)) q123 (@Rep.reidx _ _ _ q73 q75 q76 q102) :);
        have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Temp I) w q73) _ q124 :); have q126 := (@Transfer.Prog.models_push q102.stage ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp I)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (ieval w q73) (fun i => ⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q102.run i))))))))⟩) (fun i => q45 (q60.run (q64.run
        (q70.run (q74.run (q102.run i))))) (q75 (q102.run i))) q105 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) _ q101 _ q103 q126 q104 :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _
        (@spin._proof_1 I q101 (ieval w q73)) _ q127 :); have q129 := (Transfer.tr_eq _ _ (ieval v q73) (spin q101 (ieval w q73)) _ _ q121 q128 :); (Transfer.tr_and _ _ _ _ (Transfer.tr_eq _ _ q99 (sew q101) _ _ q115 q116) q129 :) :);
        have q132 := (@Transfer.tr_ex q74.stage (HPerm I) (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) ≃ q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) (fun f =>
        q99 = sew f ∧ ieval v q73 = spin f (ieval w q73)) (fun i f => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))) (q75 i) = Equiv.arrowCongr f (Equiv.refl Bool) ∧ q35 (q44.run (q60.run (q64.run (q70.run (q74.run i)))))
        (q75 i) = fun i_1 => q45 (q60.run (q64.run (q70.run (q74.run i)))) (q75 i) (DFunLike.coe (Equiv.symm f) i_1)) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ I _ _ q87 q86)) q131 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run i))))))) → Bool)) (@Transfer.Prog.models_empty q74.stage) q92 :); have q134 := (Transfer.Prog.rep_readType _ (fun ρ => Finset ρ.2) _ _ q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Menu I) _
        (fun i => Finset ((q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool))) q78 q134 :); have q136 := (Rep.reidx
        (@Rep.reidx _ _ _ menu _ (@Rep.reidx _ _ _ menu q61 q62 q64) q70) q74 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J.obj (Menu I)) _ menu _ (fun i => q61 (q64.run (q70.run (q74.run i)))) q135 q136 :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ q75 q137 q76 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Menu I) menu q73) _ q138 :);
        have q140 := (@Transfer.Prog.models_push q74.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q21) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q21) (ieval menu q73) (fun i => ⟨PUnit.unit, (q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool)⟩) (fun i => q61 (q64.run (q70.run (q74.run i)))
        (q75 i)) q133 q139 :); have q141 := (@Transfer.Prog.models_push q74.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2) q21 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset q21)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q21) (ieval menu q73)) q99 (fun i => ⟨⟨PUnit.unit, (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool) ≃ (q11 (q24.run (q34.run
        (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool)⟩, q61 (q64.run (q70.run (q74.run i))) (q75 i)⟩) (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))) (q75 i)) q140 q97 :);
        have q142 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q141 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Temp I) _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run i))))))) → ℝ) q78 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q87 (@Transfer.tr_std _ Type ℝ))) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ v _
        (fun i => q35 (q44.run (q60.run (q64.run (q70.run (q74.run i)))))) q143 (Rep.reidx q118 q74) :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ q75 q144 q76 :);
        have q146 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Temp I) v q73) _ q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ w _ (fun i => q45 (q60.run (q64.run (q70.run
        (q74.run i))))) q143 q122 :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ q75 q147 q76 :); have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Temp I) w q73) _ q148 :);
        have q150 := (Transfer.tr_eq _ _ (ieval v q73) (ieval w q73) _ _ q146 q149 :); have q323 := (fun (q151 : NSA.Obj.El q152) (q153 : Reidx q74.stage) (q154 : (i : ShelfModel.Sample) → Finset (q11 (q24.run (q34.run (q44.run (q60.run
        (q64.run (q70.run (q74.run (q153.run i)))))))))) (q155 : Rep q153.stage q151 q154) => have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q153.run i))))))))) (@Transfer.Prog.models_empty q153.stage) (@Rep.reidx _ q5 _ I _ q86 q153) :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed ℝ) _ (fun i => ℝ) q156 (@Transfer.tr_std q153.stage Type ℝ) :);
        have q158 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run i)))))))))) (@Transfer.Prog.models_empty q153.stage) (@Rep.reidx _ _ _ J.obj _ q77 q153) :); have q160 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (Temp I) _ (fun i => q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i)))))))) → ℝ) q159 q158 :); have q161 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q37 _ v _ (fun i => q35 (q44.run (q60.run (q64.run (q70.run
        (q74.run (q153.run i))))))) q160 (@Rep.reidx _ q37 _ v _ (Rep.reidx q118 q74) q153) :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q153.run i)) q161
        (@Rep.reidx _ _ _ q73 q75 q76 q153) :); have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (Temp I) v q73) _ q162 :); have q164 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q152 _ q151 _ q154 q156 q155 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1) q164 (@Transfer.tr_std q153.stage ℝ 1) :); have q166 := (Transfer.Prog.rep_read _ _ _ _ _
        (@indicator._proof_1 I q151 1) _ q165 :); have q167 := (Transfer.tr_eq _ _ (ieval v q73) (indicator q151) _ _ q163 q166 :); have q234 := (fun (q168 : NSA.Obj.El q14) (q169 : Reidx q153.stage) (q170 : (i : ShelfModel.Sample) → q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run i))))))))) → Bool) (q171 : Rep q169.stage q168 q170) => have q172 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run i)))))))))) (@Transfer.Prog.models_empty q169.stage) (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q169) :);
        have q173 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q172 (@Transfer.tr_std q169.stage Type Bool) :); have q174 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q173 :); have q232 := (fun
        (q175 : NSA.Obj.El q14) (q176 : Reidx q169.stage) (q177 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run i)))))))))) → Bool)
        (q178 : Rep q176.stage q175 q177) => have q210 := (fun (q179 : NSA.Obj.El I) (q180 : Reidx q176.stage) (q181 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run
        (q176.run (q180.run i)))))))))))) (q182 : Rep q180.stage q179 q181) => have q183 := (Rep.reidx (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q169) q176) q180 :);
        have q184 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i))))))))))))
        (@Transfer.Prog.models_empty q180.stage) q183 :); have q185 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q152 _ q151 _ (fun i => q154 (q169.run (q176.run (q180.run i)))) q184 (@Rep.reidx _ q152 _ q151 _
        (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 q154 q155 q169) q176) q180) :); have q186 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q179 _ q181 q185 q182 :); have q187 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2 ∈ ρ.1.2) _ _ q186 :); have q188 := (@ieval._proof_1 I Bit (HEquiv.eval q99 q168) q179 :); have q189 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run (q153.run (q169.run (q176.run (q180.run i))))))))))) → Bool) (@Transfer.Prog.models_empty q180.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q184
        (@Transfer.tr_std _ Type Bool))) :); have q190 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q180.run i))))))))))) → Bool) q189 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q184 (@Transfer.tr_std _ Type Bool))) :); have q191 := (Rep.reidx (@Rep.reidx _ _ _ J.obj _
        (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ q77 q153) q169) q176) q180 :); have q192 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i))))))))))))) (@Transfer.Prog.models_empty q180.stage) q191 :); have q193 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i))))))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q180.run i))))))))))) → Bool)) q192 (@Transfer.Prog.rep_readType _ _ _ _ _ q190) :); have q194 := (Rep.reidx (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g _ (Rep.reidx
        (Rep.reidx q94 q70) q74) q153) q169) q176) q180 :); have q195 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ g _ (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q180.run i))))))))))) q193 q194 :); have q196 := (Rep.reidx (@Rep.reidx _ _ _ q73 _ (@Rep.reidx _ _ _ q73 _ (@Rep.reidx _ _ _ q73 q75 q76 q153) q169) q176) q180 :); have q197 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q153.run (q169.run (q176.run (q180.run i))))) q195 q196 :); have q198 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj q21 g q73) _ q197 :);
        have q199 := (@Transfer.Prog.models_push q180.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q14 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q14) q14) q99 (fun i => ⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q180.run i))))))))))) → Bool⟩, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i))))))))))) → Bool⟩) (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q153.run (q169.run (q176.run (q180.run i)))))))))) (q75 (q153.run (q169.run (q176.run (q180.run i)))))) q190 q198 :); have q200 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q168 _ (fun i => q170 (q176.run
        (q180.run i))) q199 (@Rep.reidx _ q14 _ q168 _ (@Rep.reidx _ q14 _ q168 q170 q171 q176) q180) :); have q201 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q99 q168) _ q200 :);
        have q202 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q184 (@Transfer.tr_std q180.stage Type Bool) :); have q203 := (@Transfer.Prog.models_push q180.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) Bit) (HEquiv.eval q99 q168) (fun i => ⟨⟨PUnit.unit, q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i)))))))))))⟩, Bool⟩) (fun i => DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run
        (q176.run (q180.run i)))))))))) (q75 (q153.run (q169.run (q176.run (q180.run i)))))) (q170 (q176.run (q180.run i)))) q202 q201 :); have q204 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q179 _ q181 q203 q182 :);
        have q205 := (@ieval._proof_1 I Bit (HEquiv.eval q99 q175) q179 :); have q206 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q99 q175) _ (@Transfer.Prog.models_push _ _ _ q14 _ q175 _ _ q199
        (@Rep.reidx _ q14 _ q175 q177 q178 q180)) :); have q207 := (@Transfer.Prog.models_push q180.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) Bit) (HEquiv.eval q99 q175) (fun i => ⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q180.run i)))))))))))⟩, Bool⟩) (fun i => DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q180.run i)))))))))) (q75 (q153.run (q169.run (q176.run (q180.run i)))))) (q177
        (q180.run i))) q202 q206 :); have q208 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q179 _ q181 q207 q182 :); have q209 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval q99 q168) q179) (ieval (HEquiv.eval q99 q175) q179) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q188 _ q204) (Transfer.Prog.rep_read _ _ _ _ _ q205 _ q208) :); (Transfer.tr_arrow _ _ _ _ q187 q209 :) :); have q211 := (Transfer.tr_all _ _ (fun u => u ∈ q151 → ieval
        (HEquiv.eval q99 q168) u = ieval (HEquiv.eval q99 q175) u) (fun i u => u ∈ q154 (q169.run (q176.run i)) → DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run i))))))))) (q75
        (q153.run (q169.run (q176.run i))))) (q170 (q176.run i)) u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run i))))))))) (q75 (q153.run (q169.run (q176.run i))))) (q177 i) u)
        (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q169) q176) q210 :); have q230 := (fun (q212 : NSA.Obj.El I) (q213 : Reidx q176.stage) (q214 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run (q213.run i)))))))))))) (q215 : Rep q213.stage q212 q214) => have q216 := (Rep.reidx (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _
        (@Rep.reidx _ q5 _ I _ q86 q153) q169) q176) q213 :); have q217 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run (q176.run
        (q213.run i)))))))))))) (@Transfer.Prog.models_empty q213.stage) q216 :); have q218 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q152 _ q151 _ (fun i => q154 (q169.run (q176.run (q213.run i)))) q217
        (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 q154 q155 q169) q176) q213) :); have q219 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q212 _ q214 q218 q215 :);
        have q220 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q219 :); have q221 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q217 (@Transfer.tr_std q213.stage Type Bool) :);
        have q222 := (Rep.reidx (@Rep.reidx _ q14 _ q168 q170 q171 q176) q213 :); have q223 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q168 _ (fun i => q170 (q176.run (q213.run i))) q221 q222 :);
        have q224 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q212 _ q214 q223 q215 :); have q225 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q168 q212) _ q224 :); have q226 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q175 _ (fun i => q177 (q213.run i)) q221 (@Rep.reidx _ q14 _ q175 q177 q178 q213) :); have q227 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q212 _ q214 q226 q215 :);
        have q228 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q175 q212) _ q227 :); have q229 := (Transfer.tr_eq _ _ (ieval q168 q212) (ieval q175 q212) _ _ q225 q228 :); (Transfer.tr_arrow _ _ _ _ q220 q229 :) :);
        have q231 := (Transfer.tr_all _ _ (fun u => u ∈ q151 → ieval q168 u = ieval q175 u) (fun i u => u ∈ q154 (q169.run (q176.run i)) → q170 (q176.run i) u = q177 i u) (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _
        (@Rep.reidx _ q5 _ I _ q86 q153) q169) q176) q230 :); (Transfer.tr_iff _ _ _ _ q211 q231 :) :); (@Transfer.tr_all q169.stage q14 (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run
        (q169.run i))))))))) → Bool) (fun y => (∀ u ∈ q151, ieval (HEquiv.eval q99 q168) u = ieval (HEquiv.eval q99 y) u) ↔ ∀ u ∈ q151, ieval q168 u = ieval y u) (fun i y => (∀ u ∈ q154 (q169.run i), DFunLike.coe (q25 (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run i)))))))) (q75 (q153.run (q169.run i)))) (q170 i) u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q169.run i)))))))) (q75 (q153.run
        (q169.run i)))) y u) ↔ ∀ u ∈ q154 (q169.run i), q170 i u = y u) q174 q232 :) :); have q235 := (Transfer.tr_all q14 _ (fun x => ∀ (y : NSA.Obj.El q14), (∀ u ∈ q151, ieval (HEquiv.eval q99 x) u = ieval
        (HEquiv.eval q99 y) u) ↔ ∀ u ∈ q151, ieval x u = ieval y u) (fun i x => ∀ (y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i)))))))) → Bool), (∀ u ∈ q154 i, DFunLike.coe (q25 (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run i))))))) (q75 (q153.run i))) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i))))))) (q75 (q153.run i))) y u) ↔ ∀ u ∈ q154 i, x u = y u)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q156 (@Transfer.tr_std _ Type Bool))) q234 :); have q236 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ 1 _ (fun i => 1)
        (@Transfer.Prog.models_empty q153.stage) (@Transfer.tr_std q153.stage ℝ 1) :); have q237 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNegHy._proof_1 ℝ Real.instNeg 1) _ q236 :); have q238 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (-1) _ (fun i => -1) q164 q237 :); have q239 := (Transfer.Prog.rep_read _ _ _ _ _ (@indicator._proof_1 I q151 (-1)) _ q238 :); have q240 := (Transfer.tr_eq _ _ (ieval v q73) (indicator q151 (-1)) _ _ q163 q239 :);
        let q262 := (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q152 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) q151 :); have q320 := (fun (q241 : NSA.Obj.El q14) (q242 : Reidx q153.stage)
        (q243 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i))))))))) → Bool) (q244 : Rep q242.stage q241 q243) => have q245 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i)))))))))) (@Transfer.Prog.models_empty q242.stage) (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q242) :);
        have q246 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q245 (@Transfer.tr_std q242.stage Type Bool) :); have q247 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q246 :); have q318 := (fun
        (q248 : NSA.Obj.El q14) (q249 : Reidx q242.stage) (q250 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run i)))))))))) → Bool)
        (q251 : Rep q249.stage q248 q250) => have q290 := (fun (q252 : NSA.Obj.El I) (q253 : Reidx q249.stage) (q254 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run
        (q249.run (q253.run i)))))))))))) (q255 : Rep q253.stage q252 q254) => have q256 := (Rep.reidx (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q242) q249) q253 :);
        have q257 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i))))))))))))
        (@Transfer.Prog.models_empty q253.stage) q256 :); have q260 := (fun (q258 : ShelfModel.Sample) => q65 (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run q258)))))) :); have q261 := (Transfer.Prog.models_push _ (fun ρ =>
        Finset ρ.2) q152 _ q151 _ (fun i => q154 (q242.run (q249.run (q253.run i)))) q257 (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 q154 q155 q242) q249) q253) :);
        have q263 := (@Transfer.Prog.models_assumeProof q253.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ q262 qi1 (fun i => ⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q153.run (q242.run (q249.run (q253.run i)))))))))))⟩, q154 (q242.run (q249.run (q253.run i)))⟩) q260 q261 :); have q264 := (Transfer.Prog.rep_read _ _ _ _ _ (@oppSet._proof_2 _ qi1 q151) _ q263 :);
        have q265 := (@Transfer.Prog.models_push q253.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q152 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (oppSet q151) (fun i => ⟨PUnit.unit, q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i)))))))))))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run (q153.run (q242.run (q249.run (q253.run i)))))))))))⟩, q154 (q242.run (q249.run (q253.run i)))⟩, q65 (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i))))))⟩)) q257 q264 :);
        have q266 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q252 _ q254 q265 q255 :); have q267 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q266 :); have q268 := (@ieval._proof_1 I Bit
        (HEquiv.eval q99 q241) q252 :); have q269 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q253.run i))))))))))) → Bool) (@Transfer.Prog.models_empty q253.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q257 (@Transfer.tr_std _ Type Bool))) :);
        have q270 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q14 _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i))))))))))) → Bool) q269
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q257 (@Transfer.tr_std _ Type Bool))) :); have q271 := (Rep.reidx (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _
        (@Rep.reidx _ _ _ J.obj _ q77 q153) q242) q249) q253 :); have q272 := (Transfer.Prog.models_push _ (fun ρ => Type 3) (GermKit.U.standard (Type 3)) _ J.obj _ (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run (q153.run (q242.run (q249.run (q253.run i))))))))))))) (@Transfer.Prog.models_empty q253.stage) q271 :); have q273 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ q21 _ (fun i => (q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i))))))))))) → Bool) ≃ (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q253.run i))))))))))) → Bool)) q272 (@Transfer.Prog.rep_readType _ _ _ _ _ q270) :); have q274 := (Rep.reidx (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g _ (@Rep.reidx _ q27 _ g _ (Rep.reidx
        (Rep.reidx q94 q70) q74) q153) q242) q249) q253 :); have q275 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q27 _ g _ (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q253.run i))))))))))) q273 q274 :); have q276 := (Rep.reidx (@Rep.reidx _ _ _ q73 _ (@Rep.reidx _ _ _ q73 _ (@Rep.reidx _ _ _ q73 q75 q76 q153) q242) q249) q253 :); have q277 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.1.2) J.obj _ q73 _ (fun i => q75 (q153.run (q242.run (q249.run (q253.run i))))) q275 q276 :); have q278 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj q21 g q73) _ q277 :);
        have q279 := (@Transfer.Prog.models_push q253.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q14 q14) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q14) q14) q99 (fun i => ⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q253.run i))))))))))) → Bool⟩, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i))))))))))) → Bool⟩) (fun i => q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q153.run (q242.run (q249.run (q253.run i)))))))))) (q75 (q153.run (q242.run (q249.run (q253.run i)))))) q270 q278 :); have q280 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q14 _ q241 _ (fun i => q243 (q249.run
        (q253.run i))) q279 (@Rep.reidx _ q14 _ q241 _ (@Rep.reidx _ q14 _ q241 q243 q244 q249) q253) :); have q281 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q99 q241) _ q280 :);
        have q282 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ Bit _ (fun i => Bool) q257 (@Transfer.tr_std q253.stage Type Bool) :); have q283 := (@Transfer.Prog.models_push q253.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) Bit) (HEquiv.eval q99 q241) (fun i => ⟨⟨PUnit.unit, q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i)))))))))))⟩, Bool⟩) (fun i => DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run
        (q249.run (q253.run i)))))))))) (q75 (q153.run (q242.run (q249.run (q253.run i)))))) (q243 (q249.run (q253.run i)))) q282 q281 :); have q284 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q252 _ q254 q283 q255 :);
        have q285 := (@ieval._proof_1 I Bit (HEquiv.eval q99 q248) q252 :); have q286 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q14 q14 q99 q248) _ (@Transfer.Prog.models_push _ _ _ q14 _ q248 _ _ q279
        (@Rep.reidx _ q14 _ q248 q250 q251 q253)) :); have q287 := (@Transfer.Prog.models_push q253.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) Bit) (HEquiv.eval q99 q248) (fun i => ⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q253.run i)))))))))))⟩, Bool⟩) (fun i => DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q253.run i)))))))))) (q75 (q153.run (q242.run (q249.run (q253.run i)))))) (q250
        (q253.run i))) q282 q286 :); have q288 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q252 _ q254 q287 q255 :); have q289 := (Transfer.tr_eq _ _ (ieval (HEquiv.eval q99 q241) q252) (ieval (HEquiv.eval q99 q248) q252) _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q268 _ q284) (Transfer.Prog.rep_read _ _ _ _ _ q285 _ q288) :); (Transfer.tr_arrow _ _ _ _ q267 q289 :) :); have q291 := (Transfer.tr_all _ _ (fun u => u ∈ oppSet q151 → ieval
        (HEquiv.eval q99 q241) u = ieval (HEquiv.eval q99 q248) u) (fun i u => u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run
        (q249.run i))))))))))⟩, q154 (q242.run (q249.run i))⟩, q65 (q70.run (q74.run (q153.run (q242.run (q249.run i)))))⟩) → DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run i)))))))))
        (q75 (q153.run (q242.run (q249.run i))))) (q243 (q249.run i)) u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run i))))))))) (q75 (q153.run (q242.run (q249.run i))))) (q250 i) u)
        (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q242) q249) q290 :); have q316 := (fun (q292 : NSA.Obj.El I) (q293 : Reidx q249.stage) (q294 : (i : ShelfModel.Sample) → q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run i)))))))))))) (q295 : Rep q293.stage q292 q294) => have q296 := (Rep.reidx (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _
        (@Rep.reidx _ q5 _ I _ q86 q153) q242) q249) q293 :); have q297 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ I _ (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run
        (q293.run i)))))))))))) (@Transfer.Prog.models_empty q293.stage) q296 :); have q300 := (fun (q298 : ShelfModel.Sample) => q65 (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run q298)))))) :);
        have q301 := (Transfer.Prog.models_push _ (fun ρ => Finset ρ.2) q152 _ q151 _ (fun i => q154 (q242.run (q249.run (q293.run i)))) q297 (@Rep.reidx _ q152 _ q151 _ (@Rep.reidx _ q152 _ q151 _
        (@Rep.reidx _ q152 _ q151 q154 q155 q242) q249) q293) :); have q302 := (@Transfer.Prog.models_assumeProof q293.stage ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => Finite ρ.1.2) _ q262 qi1 (fun i => ⟨⟨PUnit.unit, q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run i)))))))))))⟩, q154 (q242.run (q249.run (q293.run i)))⟩) q300 q301 :); have q303 := (Transfer.Prog.rep_read _ _ _ _ _
        (@oppSet._proof_2 _ qi1 q151) _ q302 :); have q304 := (@Transfer.Prog.models_push q293.stage ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) q152 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) (oppSet q151)
        (fun i => ⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run i)))))))))))⟩) (fun i => Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run
        (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run i)))))))))))⟩, q154 (q242.run (q249.run (q293.run i)))⟩, q65 (q70.run (q74.run (q153.run (q242.run (q249.run (q293.run i))))))⟩)) q297 q303 :);
        have q305 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ q292 _ q294 q304 q295 :); have q306 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q305 :); have q307 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q5 _ Bit _ (fun i => Bool) q297 (@Transfer.tr_std q293.stage Type Bool) :); have q308 := (Rep.reidx (@Rep.reidx _ q14 _ q241 q243 q244 q249) q293 :); have q309 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2)
        (Arr I Bit) _ q241 _ (fun i => q243 (q249.run (q293.run i))) q307 q308 :); have q310 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q292 _ q294 q309 q295 :); have q311 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I Bit q241 q292) _ q310 :); have q312 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I Bit) _ q248 _ (fun i => q250 (q293.run i)) q307 (@Rep.reidx _ q14 _ q248 q250 q251 q293) :);
        have q313 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q292 _ q294 q312 q295 :); have q314 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I Bit q248 q292) _ q313 :); have q315 := (Transfer.tr_eq _ _
        (ieval q241 q292) (ieval q248 q292) _ _ q311 q314 :); (Transfer.tr_arrow _ _ _ _ q306 q315 :) :); have q317 := (Transfer.tr_all _ _ (fun u => u ∈ oppSet q151 → ieval q241 u = ieval q248 u) (fun i u => u ∈ Set.Finite.toFinset
        (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run (q249.run i))))))))))⟩, q154 (q242.run (q249.run i))⟩, q65 (q70.run (q74.run (q153.run (q242.run
        (q249.run i)))))⟩) → q243 (q249.run i) u = q250 i u) (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ (@Rep.reidx _ q5 _ I _ q86 q153) q242) q249) q316 :); (Transfer.tr_iff _ _ _ _ q291 q317 :) :); (@Transfer.tr_all q242.stage q14
        (fun i => q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i))))))))) → Bool) (fun y => (∀ u ∈ oppSet q151, ieval (HEquiv.eval q99 q241) u = ieval
        (HEquiv.eval q99 y) u) ↔ ∀ u ∈ oppSet q151, ieval q241 u = ieval y u) (fun i y => (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run
        (q242.run i)))))))))⟩, q154 (q242.run i)⟩, q65 (q70.run (q74.run (q153.run (q242.run i))))⟩), DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i)))))))) (q75 (q153.run (q242.run i))))
        (q243 i) u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i)))))))) (q75 (q153.run (q242.run i)))) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run
        (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run (q242.run i)))))))))⟩, q154 (q242.run i)⟩, q65 (q70.run (q74.run (q153.run (q242.run i))))⟩), q243 i u = y u) q247 q318 :) :); have q321 := (Transfer.tr_all q14 _ (fun x =>
        ∀ (y : NSA.Obj.El q14), (∀ u ∈ oppSet q151, ieval (HEquiv.eval q99 x) u = ieval (HEquiv.eval q99 y) u) ↔ ∀ u ∈ oppSet q151, ieval x u = ieval y u) (fun i x => ∀ (y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run
        (q153.run i)))))))) → Bool), (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i))))))))⟩, q154 i⟩, q65 (q70.run (q74.run
        (q153.run i)))⟩), DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i))))))) (q75 (q153.run i))) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i))))))) (q75
        (q153.run i))) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run (q153.run i))))))))⟩, q154 i⟩, q65 (q70.run (q74.run (q153.run i)))⟩), x u = y u)
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ _ _ _ q156 (@Transfer.tr_std _ Type Bool))) q320 :); (Transfer.tr_or _ _ _ _ (Transfer.tr_and _ _ _ _ q167 q235)
        (Transfer.tr_and _ _ _ _ q240 q321) :) :); have q324 := (@Transfer.tr_ex q74.stage q152 (fun i => Finset (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))))) (fun s =>
        (ieval v q73 = indicator s ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ s, ieval (HEquiv.eval q99 x) u = ieval (HEquiv.eval q99 y) u) ↔ ∀ u ∈ s, ieval x u = ieval y u) ∨ ieval v q73 = indicator s
        (-1) ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ oppSet s, ieval (HEquiv.eval q99 x) u = ieval (HEquiv.eval q99 y) u) ↔ ∀ u ∈ oppSet s, ieval x u = ieval y u) (fun (i : ShelfModel.Sample) => fun (s : Finset (q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run i))))))))) => @Or (@And (@Eq (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → ℝ) (q35 (q44.run (q60.run (q64.run (q70.run (q74.run i))))) (q75 i)) (fun (x151 : q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) => @ite ℝ (x151 ∈ s) (@Finset.decidableMem (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) (fun a b => Classical.propDecidable
        (a = b)) x151 s) 1 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool), (∀ u ∈ s, DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))
        (q75 i)) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))) (q75 i)) y u) ↔ ∀ u ∈ s, x u = y u)) (@And (@Eq (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → ℝ) (q35
        (q44.run (q60.run (q64.run (q70.run (q74.run i))))) (q75 i)) (fun (x151 : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))) => @ite ℝ (x151 ∈ s) (@Finset.decidableMem (q11 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run (q74.run i)))))))) (fun a b => Classical.propDecidable (a = b)) x151 s) (-1) 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))) → Bool), (∀ u ∈ Set.Finite.toFinset
        (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))))⟩, s⟩, q65 (q70.run (q74.run i))⟩), DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i))))))
        (q75 i)) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run (q74.run i)))))) (q75 i)) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run
        (q74.run i)))))))⟩, s⟩, q65 (q70.run (q74.run i))⟩), x u = y u))) (@Transfer.Prog.rep_readType _ _ _ _ _ q87) q323 :); have q325 := (Transfer.tr_and _ _ _ _ q142 (Transfer.tr_and _ _ _ _ q150 q324) :);
        have q326 := (Transfer.tr_and _ _ _ _ (@Transfer.tr_not _ _ _ q85) (Transfer.tr_or _ _ _ _ q132 q325) :); have q327 := (Transfer.Prog.models_push _ (fun ρ => Type) q5 _ (fixed Prop) _ (fun i => Prop) q78
        (@Transfer.tr_std q74.stage Type Prop) :); have q328 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J.obj (fixed Prop)) _ q69 _ (fun i => q71 (q74.run i)) q327 (Rep.reidx q72 q74) :);
        have q329 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J.obj _ q73 _ q75 q328 q76 :); have q330 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J.obj (fixed Prop) q69 q73) _ q329 :);
        have q331 := (Transfer.Prog.models_push _ (fun ρ => Prop) (fixed Prop) _ (ieval q69 q73) _ (fun i => q71 (q74.run i) (q75 i)) (@Transfer.Prog.models_empty q74.stage) q330 :); have q332 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.2) _ _ q331 :); (Transfer.tr_iff _ (q73 ∈ q69) _ _ (Transfer.tr_or _ _ _ _ q100 q326) q332 :) :); (@Transfer.tr_all q70.stage J.obj (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))))) (fun a =>
        ieval b a = off ∧ ieval g a = 1 ∨ ieval b a ≠ off ∧ ((∃ f, ieval g a = sew f ∧ ieval v a = spin f
        (ieval w a)) ∨ ieval g a ∈ ieval menu a ∧ ieval v a = ieval w a ∧ ∃ s, (ieval v a = indicator s ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ s, ieval (HEquiv.eval (ieval g a) x) u = ieval (HEquiv.eval
        (ieval g a) y) u) ↔ ∀ u ∈ s, ieval x u = ieval y u) ∨ ieval v a = indicator s (-1) ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ oppSet s, ieval (HEquiv.eval (ieval g a) x) u = ieval (HEquiv.eval
        (ieval g a) y) u) ↔ ∀ u ∈ oppSet s, ieval x u = ieval y u) ↔ a ∈ q69) (fun (i : ShelfModel.Sample) => fun (a : q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))))) => @Iff (@Or (q9 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run i)))))) a = false ∧ q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a = Equiv.refl (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))) → Bool)) (@And (¬q9 (q24.run (q34.run (q44.run
        (q60.run (q64.run (q70.run i)))))) a = false) (@Or (∃ f, q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a = Equiv.arrowCongr f (Equiv.refl Bool) ∧ q35 (q44.run (q60.run (q64.run (q70.run i)))) a = fun i_1 => q45 (q60.run
        (q64.run (q70.run i))) a (DFunLike.coe (Equiv.symm f) i_1)) (@And (q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a ∈ q61 (q64.run (q70.run i)) a) (@And (q35 (q44.run (q60.run (q64.run (q70.run i)))) a = q45 (q60.run
        (q64.run (q70.run i))) a) (@Exists (Finset (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))))) (fun (s : Finset (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))))) => @Or (@And (@Eq (q11 (q24.run
        (q34.run (q44.run (q60.run (q64.run (q70.run i)))))) → ℝ) (q35 (q44.run (q60.run (q64.run (q70.run i)))) a) (fun (x105 : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))) => @ite ℝ (x105 ∈ s) (@Finset.decidableMem
        (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))) (fun a b => Classical.propDecidable (a = b)) x105 s) 1 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run
        (q70.run i)))))) → Bool), (∀ u ∈ s, DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a) y u) ↔ ∀ u ∈ s, x u = y u)) (@And (@Eq (q11
        (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i)))))) → ℝ) (q35 (q44.run (q60.run (q64.run (q70.run i)))) a) (fun (x105 : q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))) => @ite ℝ (x105 ∈ s)
        (@Finset.decidableMem (q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))) (fun a b => Classical.propDecidable (a = b)) x105 s) (-1) 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run
        (q70.run i)))))) → Bool), (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run (q70.run i))))))⟩, s⟩, q65 (q70.run i)⟩), DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run
        (q70.run i))))) a) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run (q70.run i))))) a) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run
        (q70.run i))))))⟩, s⟩, q65 (q70.run i)⟩), x u = y u))))))))) (q71 i a)) (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ (@Rep.reidx _ _ _ J.obj _ q56 q60) q64) q70) q334 :) :); have q337 := (@Transfer.tr_ex q64.stage
        (IPred J.obj) (fun i => q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) → Prop) (fun q => ∀ (a : NSA.Obj.El J.obj), ieval b a = off ∧ ieval g a = 1 ∨ ieval b a ≠ off ∧ ((∃ f, ieval g a = sew f ∧ ieval v a = spin f
        (ieval w a)) ∨ ieval g a ∈ ieval menu a ∧ ieval v a = ieval w a ∧ ∃ s, (ieval v a = indicator s ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ s, ieval (HEquiv.eval (ieval g a) x) u = ieval (HEquiv.eval
        (ieval g a) y) u) ↔ ∀ u ∈ s, ieval x u = ieval y u) ∨ ieval v a = indicator s (-1) ∧ ∀ (x y : NSA.Obj.El q14), (∀ u ∈ oppSet s, ieval (HEquiv.eval (ieval g a) x) u = ieval (HEquiv.eval
        (ieval g a) y) u) ↔ ∀ u ∈ oppSet s, ieval x u = ieval y u) ↔ a ∈ q) (fun (i : ShelfModel.Sample) => fun (q : q2 (q8.run (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) → Prop) => ∀ (a : q2 (q8.run (q24.run (q34.run (q44.run
        (q60.run (q64.run i))))))), @Iff (@Or (q9 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) a = false ∧ q25 (q34.run (q44.run (q60.run (q64.run i)))) a = Equiv.refl (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) → Bool))
        (@And (¬q9 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) a = false) (@Or (∃ f, q25 (q34.run (q44.run (q60.run (q64.run i)))) a = Equiv.arrowCongr f (Equiv.refl Bool) ∧ q35 (q44.run (q60.run (q64.run i))) a = fun i_1 => q45
        (q60.run (q64.run i)) a (DFunLike.coe (Equiv.symm f) i_1)) (@And (q25 (q34.run (q44.run (q60.run (q64.run i)))) a ∈ q61 (q64.run i) a) (@And (q35 (q44.run (q60.run (q64.run i))) a = q45 (q60.run (q64.run i)) a) (@Exists (Finset (q11
        (q24.run (q34.run (q44.run (q60.run (q64.run i))))))) (fun (s : Finset (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))))) => @Or (@And (@Eq (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) → ℝ) (q35 (q44.run (q60.run
        (q64.run i))) a) (fun (x101 : q11 (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) => @ite ℝ (x101 ∈ s) (@Finset.decidableMem (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) (fun a b => Classical.propDecidable
        (a = b)) x101 s) 1 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) → Bool), (∀ u ∈ s, DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run i)))) a) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run
        (q64.run i)))) a) y u) ↔ ∀ u ∈ s, x u = y u)) (@And (@Eq (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i))))) → ℝ) (q35 (q44.run (q60.run (q64.run i))) a) (fun (x101 : q11 (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) =>
        @ite ℝ (x101 ∈ s) (@Finset.decidableMem (q11 (q24.run (q34.run (q44.run (q60.run (q64.run i)))))) (fun a b => Classical.propDecidable (a = b)) x101 s) (-1) 0)) (∀ (x y : q11 (q24.run (q34.run (q44.run (q60.run
        (q64.run i))))) → Bool), (∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run (q64.run i)))))⟩, s⟩, q65 i⟩), DFunLike.coe (q25 (q34.run (q44.run (q60.run
        (q64.run i)))) a) x u = DFunLike.coe (q25 (q34.run (q44.run (q60.run (q64.run i)))) a) y u) ↔ ∀ u ∈ Set.Finite.toFinset (oppSet._proof_1 ⟨⟨⟨PUnit.unit, q11 (q24.run (q34.run (q44.run (q60.run
        (q64.run i)))))⟩, s⟩, q65 i⟩), x u = y u))))))))) (q a)) q68 q336 :); have q342 := (fun (q338 : ShelfModel.Sample) => let q339 := (q44.run (q60.run (q64.run q338)) :); let q340 := (q24.run (q34.run q339) :); (@q0 (q2 (q8.run q340))
        (q9 q340) _ (q25 (q34.run q339)) (q35 q339) (q45 (q60.run (q64.run q338))) (q61 (q64.run q338)) (q65 q338) :) :); (Transfer.doneBase q64.stage _ (Transfer.finish _ _ q337 q342) :) :);
        (Transfer.dischargeProof _ _ _ qi1 _ q63 q344 :) :); (Transfer.discharge _ _ (Arr J.obj (Menu I)) _ _ q59 q345 :) :); (Transfer.discharge _ _ q37 _ _ q43 q347 :) :); (Transfer.discharge _ _ q37 _ _ q33 q348 :) :);
        (Transfer.discharge _ _ q27 _ _ q23 q349 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8.stage (Type 1) Type) q350 :) :); (Transfer.discharge _ _ (Arr J.obj Bit) _ _ q7 q352 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 4) (Type 3)) q354 :)
      exact Transfer.doneClose _ _ q356); rename_i qc0; clear I qc0 legal_permitted menu hm b hb g hg v hv w hw; intro capture b I g v w menu _); exact ⟨_, fun _ => Iff.rfl⟩

theorem legal_charge : Legal (@charge p G k C) := by unfold charge; exact fun I => plot_fun (α := fun i => HX.Obj C) (β := fun i x => Sheet p x → NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El
                                                       (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) fun J r x a => plot_fun (α := fun i => Sheet p (x i)) (β := fun i x => NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El (HPerm
                                                       (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) fun J_1 r x_1 a_1 => plot_fun (α := fun i => NSA.Obj.El Bit) (β := fun i x => NSA.Obj.El Key → NSA.Obj.El (HPerm
                                                       (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => NSA.Obj.El Key) (β := fun i x => NSA.Obj.El (HPerm
                                                       (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => NSA.Obj.El (HPerm (Packet p.I))) (β := fun i x => NSA.Obj.El
                                                       (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => NSA.Obj.El (Pad p)) (β := fun i x => NSA.Obj.El (Pad p) → Scale.R G) fun J_5 r_4 x_5 a_5 =>
                                                       plot_fun (α := fun i => NSA.Obj.El (Pad p)) (β := fun i x => Scale.R G) fun J_6 r_5 x_6 a_6 => Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (f := fun i y =>
                                                       Scale.res G price * ite (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i)))
                                                       (h := Classical.propDecidable (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play
                                                       (x_6 i)))) |defect (V := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2
                                                       (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)| 0 - y) (Plot.app (α := fun i =>
  Scale.R G) (β := fun i x => Scale.R G → Scale.R G) (Scale.legal_sub J_6) (x := fun i => Scale.res G price * ite (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5
  (ieval r_5 i))) (play (x_6 i))) (h := Classical.propDecidable (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i)))) |defect (V := x (ieval r
  (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4
  (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)| 0) (Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G → Scale.R G) (Scale.legal_mul J_6) (legal_auto
  (Scale.res G price) J_6)) (x := fun i => ite (permitted p.menu (x_2 (ieval r_2
                                                                (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i))) (h := Classical.propDecidable (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i)))) |defect (V := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)| 0) (@plot_ite _ (fun i => Scale.R G) _ _ (fun i => permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i))) (fun i => Classical.propDecidable (permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i))) (play (x_6 i)))) _ _ (Plot.app (α := fun i => NSA.Obj.El (Temp p.I)) (β := fun i x => Prop) (f := fun i => permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i))) (play (x_5 (ieval r_5 i)))) (Plot.app (α := fun i => NSA.Obj.El (Temp p.I)) (β := fun i x => NSA.Obj.El (Temp p.I) → Prop) (f := fun i => permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_4 (ieval r_4 (ieval r_5 i)))) (Plot.app (α := fun i => NSA.Obj.El (HPerm (Packet p.I))) (β := fun i x => NSA.Obj.El (Temp p.I) → NSA.Obj.El (Temp p.I) → Prop) (f := fun i => permitted p.menu (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (Plot.app (α := fun i => NSA.Obj.El Bit) (β := fun i x => NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Temp p.I) → NSA.Obj.El (Temp p.I) → Prop) (f := fun i => permitted p.menu) (Plot.app (α := fun i => NSA.Obj.El (Menu p.I)) (β := fun i x => NSA.Obj.El Bit → NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Temp p.I) → NSA.Obj.El (Temp p.I) → Prop) (f := fun x => permitted) (legal_permitted J_6) (legal_auto p.menu J_6)) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El Bit) (Plot.asLegal (α := fun i => NSA.Obj.El Bit) a_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El (HPerm (Packet p.I))) (Plot.asLegal (α := fun i => NSA.Obj.El (HPerm (Packet p.I))) a_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i =>
                                                                NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))) (x := fun i => play (x_5 (ieval r_5 i))) (plot_opack (legal_auto p.I J_6) (legal_auto (fixed ℝ) J_6) (plot_fun (α := fun i => NSA.Obj.El p.I) (β := fun i x => NSA.Obj.El (fixed ℝ)) fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HAdd.hAdd (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J) (Plot.app (α := fun i => NSA.Obj.El p.I) (β := fun i x => NSA.Obj.El Key) (Plot.app (α := fun i => NSA.Obj.El (Arr p.I Key)) (β := fun i x => NSA.Obj.El p.I → NSA.Obj.El Key) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El (Arr p.I x) → NSA.Obj.El p.I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (Arr x B) → NSA.Obj.El x → NSA.Obj.El B) (legal_ieval J) (legal_auto p.I J)) (legal_auto Key J)) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El (Pad p)) (Plot.asLegal (α := fun i => NSA.Obj.El (Pad p)) a_5 J) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El ↑J_6) (legal_ieval_const r J) (plot_id J))))) a)))))) (legal_auto step J))))))) (x := fun i => play (x_6 i)) (plot_opack (legal_auto p.I J_6) (legal_auto (fixed ℝ) J_6) (plot_fun (α := fun i => NSA.Obj.El p.I) (β := fun i x => NSA.Obj.El (fixed ℝ)) fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HAdd.hAdd (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-limit)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => HMul.hMul (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J)
                                                                (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × ℕ) × Fin ρ.2) (fun ρ => ℕ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (legal_auto
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (count + 1)) J) (Plot.app (α := fun i => NSA.Obj.El p.I) (β := fun i x => NSA.Obj.El Key) (Plot.app
                                                                  (α := fun i => NSA.Obj.El (Arr p.I Key)) (β := fun i x => NSA.Obj.El p.I → NSA.Obj.El Key) (Plot.app (α := fun i => Obj) (β := fun i x => NSA.Obj.El
                                                                  (Arr p.I x) → NSA.Obj.El p.I → NSA.Obj.El x) (Plot.app (α := fun i => Obj) (β := fun i x => (B : Obj.{0}) → NSA.Obj.El (Arr x B) → NSA.Obj.El x → NSA.Obj.El B)
                                                                  (legal_ieval J) (legal_auto p.I J)) (legal_auto Key J)) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El (Pad p)) (Plot.asLegal (α := fun i => NSA.Obj.El
                                                                  (Pad p)) a_6 J) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => NSA.Obj.El ↑J_6) (legal_ieval_const r J)
                                                                  (plot_id J)))) a)))))) (legal_auto step J))))))) (Plot.app (α := fun i => Scale.R G) (β := fun i x => Scale.R G) (Scale.legal_abs J_6) (x := fun i => defect (V := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i)) (x_6 i)) (Plot.app (α := fun i => NSA.Obj.El (Pad p)) (β := fun i x => Scale.R G) (f := fun i => defect (V := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i))) (x_5 (ieval r_5 i))) (Plot.app (α := fun i => NSA.Obj.El (Pad p)) (β := fun i x => NSA.Obj.El (Pad p) → Scale.R G) (f := fun i => defect (V := x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))) (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) (x_4 (ieval r_4 (ieval r_5 i)))) (Plot.app (α := fun i => NSA.Obj.El (HPerm (Packet p.I))) (β := fun i x => NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) (Plot.app (α := fun i => NSA.Obj.El Key) (β := fun i x => NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) (Plot.app (α := fun i => NSA.Obj.El Bit) (β := fun i x => NSA.Obj.El Key → NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) (Plot.app (α := fun i => Sheet p (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))))) (β := fun i x => NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G) (Plot.app (α := fun i => HX.Obj C)
                                                                (β := fun i x => Sheet p x → NSA.Obj.El Bit → NSA.Obj.El Key → NSA.Obj.El (HPerm (Packet p.I)) → NSA.Obj.El (Pad p) → NSA.Obj.El (Pad p) → Scale.R G)
                                                                  (@legal_defect _ _ ‹Big G› _ _ J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (Plot.asLegal (α := fun i => HX.Obj C) a J_6) (Plot.app (α := fun i =>
                                                                  NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1)
                                                                  (legal_ieval_const r_1 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4)
                                                                  (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6)
                                                                  (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6)
                                                                  (plot_id J_6))))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x_7 => Sheet p (x (ieval r x_7))) (Plot.asLegal (α := fun i => Sheet p (x (ieval r i))) a_1 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El Bit) (Plot.asLegal (α := fun i => NSA.Obj.El Bit) a_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El Key) (Plot.asLegal (α := fun i => NSA.Obj.El Key) a_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El (HPerm (Packet p.I))) (Plot.asLegal (α := fun i => NSA.Obj.El (HPerm (Packet p.I))) a_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app
                                                                (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6)
                                                                  (plot_id J_6))))) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El (Pad p)) (Plot.asLegal (α := fun i => NSA.Obj.El (Pad p)) a_5 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6)))) a_6)) (legal_auto 0 J_6)))) (Plot.app (α := fun i => HX.Obj C) (β := fun i x => Scale.R G) (legal_dim J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J) (β := fun i x => HX.Obj C) (Plot.asLegal (α := fun i => HX.Obj C) a J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_1) (β := fun i x => NSA.Obj.El ↑J) (legal_ieval_const r J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_2) (β := fun i x => NSA.Obj.El ↑J_1) (legal_ieval_const r_1 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_3) (β := fun i x => NSA.Obj.El ↑J_2) (legal_ieval_const r_2 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_4) (β := fun i x => NSA.Obj.El ↑J_3) (legal_ieval_const r_3 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_5) (β := fun i x => NSA.Obj.El ↑J_4) (legal_ieval_const r_4 J_6) (Plot.app (α := fun i => NSA.Obj.El ↑J_6) (β := fun i x => NSA.Obj.El ↑J_5) (legal_ieval_const r_5 J_6) (plot_id J_6)))))))))

def test (X : Sheet p V) (t : Trial p) :=
  charge X (ifst (ifst (ifst t))) (isnd (ifst (ifst t))) (ival (isnd (ifst t)))
    (ifst (isnd t)) (isnd (isnd t))

theorem legal_test : Legal (@test p G k C) := by unfold test; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app
  (legal_charge J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))
  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Key) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj Bit Key)) (Queue p)) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj (ProdObj Bit Key) (Queue p))) (ProdObj (Pad p) (Pad p))) J_2) a_2)))))))
  (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push
  ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Key) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj Bit Key)) (Queue p)) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
  (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                            (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj (ProdObj Bit Key)
                                                              (Queue p))) (ProdObj (Pad p) (Pad p))) J_2) a_2))))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (HPerm (Packet p.I))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (HPerm (Packet p.I))) (HFinset.pred (queue p))) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj Bit Key)) (ISub (HFinset.pred (queue p)))) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj (ProdObj Bit Key) (ISub (HFinset.pred (queue p))))) (ProdObj (Pad p) (Pad p))) J_2) a_2))))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Pad p)) J_2) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj (ProdObj Bit Key) (Queue p))) (ProdObj (Pad p) (Pad p))) J_2) a_2))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Pad p)) (Pad p)) J_2) (Transfer.Prog.plot_read
  ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (ProdObj (ProdObj Bit Key) (Queue p))) (ProdObj (Pad p) (Pad p))) J_2) a_2))))

scoped instance : Nonempty (Trial p) :=
  ⟨ipair (ipair (ipair off Classical.ofNonempty) Classical.ofNonempty)
    (ipair Classical.ofNonempty Classical.ofNonempty)⟩

theorem max_test {X : Sheet p V} (lx : Legal X) :
    ∃ t, ∀ s, test X s ≤ test X t :=
  Legal.exists_max (by exact fun I => Plot.app (Plot.app (legal_test I) (legal_auto V I)) (lx I))

-- As in Dynamo.Fixed.
open Classical in
/-- Worst charge. Legal to take maximum since legal over testable domain. -/
def fine (X : Sheet p V) :=
  if h : Legal X then test X (max_test h).choose else 0

theorem test_le {X : Sheet p V} (lx : Legal X) (t) : test X t ≤ fine X := by
  rw [fine,dif_pos lx]
  exact (max_test lx).choose_spec t

theorem fine_le {X : Sheet p V} (lx : Legal X) {z} (h : ∀ t, test X t ≤ z) :
    fine X ≤ z := by rw [fine,dif_pos lx]; exact h _

theorem legal_fine : Legal (@fine p G _ k C) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj C), Plot x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → Sheet p (x i)), Plot x_1 → Plot fun i => fine (x_1 i) from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun J W hw X hx => (?_ : Plot fun i => fine (X i))
  obtain ⟨t,lt,h⟩ := Legal.choose_max (f := fun j => test (X j)) (by exact fun I => plot_fun fun J_1 r x a => Plot.app (Plot.app (legal_test J_1) (Plot.app (Plot.asLegal hw J_1) a)) (Plot.app (Plot.asLegal hx J_1) a))
    (by exact fun I => plot_fun fun J_1 r x a => legal_auto (Trial p) J_1)
  have e (j) : fine (X j) = test (X j) (t j) :=
    le_antisymm (fine_le (hx.legal _) (h j)) (test_le (hx.legal _) _)
  rw [funext e]
  exact Plot.app (Plot.app (Plot.app (legal_test J) hw) hx) (Plot.app (lt J) (plot_id J))

theorem allowed {X : Sheet p V} (lx : Legal X) {b a g v w}
    (ok : permitted p.menu b g (play v) (play w)) :
    G.res price * |defect X b a g v w| - V.dim ≤ fine X := by
  have mem : g ∈ queue p := by
    rcases ok with ⟨_,rfl⟩ | ⟨_,⟨f,rfl,_⟩ | ⟨m,_⟩⟩
    · exact id_queue
    · exact sew_queue f
    · exact menu_queue _ m
  have t := test_le lx
    (ipair (ipair (ipair b a) (isub g (HFinset.mem_pred.mpr mem))) (ipair v w))
  simp only [test,ifst_ipair,isnd_ipair,ival_isub] at t
  simpa only [charge,if_pos ok] using t

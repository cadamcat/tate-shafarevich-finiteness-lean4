-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Room
public import OAI.NumberTheory.ShaFiniteness.Initial.Play

/-!
# Booking a play with seating
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Setup

open OAI.NumberTheory.RankCircuits Square NSA NumberField
set_option synthInstance.maxSize 4096

variable (u : Setup) (d : OAI.NumberTheory.RankCircuits.Square.Dock u.params) (h : d.station.Seated)

def order (p : Nat.Primes) : fixed (FinEmb u.d.K p) ⟶ᵢ (nf u.d).fin (std p) :=
  Transfer.Prog.read PUnit.{1} (fun ρ => FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) Transfer.Prog.empty (Arr (fixed (FinEmb u.d.K p)) (NF.fin (nf u.d) (std p))) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
       have q2 := @Transfer.tr_std ShelfModel.Stage.first Type (FinEmb u.d.K p)
       have q3 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (FinEmb u.d.K p)) _ (fun i => FinEmb u.d.K p) q1 q2
       have q4 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
       have q5 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf u.d) _ (fun i => field u.d) q1 q4
       have q6 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
       have q7 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q5 q6
       have q8 := Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q7
       have q9 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (NF.fin (nf u.d) (std p)) _ (fun i => FinEmb (field u.d).K p) q3 q8
       have q10 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9
       exact Transfer.Prog.fits _ (fun ρ => FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) _ (Arr (fixed (FinEmb u.d.K p)) (NF.fin (nf u.d) (std p))) _ q1 q10))

include h

lemma allocation (p : Nat.Primes) : ∃ P, d.station.Seats (std p) _ (u.order p) P :=
  h _ (u.has p) _ _ (by unfold order; (suffices q0 : @Function.Bijective (FinEmb u.d.K p) (@FinEmb ((field u.d).K) ((field u.d).field) p) (fun v => v) from (by
                                          set_option backward.isDefEq.respectTransparency false in
                                          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                          have q2 := @Transfer.tr_std ShelfModel.Stage.first Type (FinEmb u.d.K p)
                                          let q3 := fixed (FinEmb u.d.K p)
                                          have q4 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q3 _ (fun i => FinEmb u.d.K p) q1 q2
                                          have q5 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
                                          have q6 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf u.d) _ (fun i => field u.d) q1 q5
                                          have q7 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
                                          have q8 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q6 q7
                                          have q9 := Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q8
                                          let q10 := NF.fin (nf u.d) (std p)
                                          have q11 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q10 _ (fun i => FinEmb (field u.d).K p) q4 q9
                                          have q12 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11
                                          let q13 := Arr q3 q10
                                          have q14 := Transfer.Prog.fits _ (fun ρ => FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) _ q13 _ q1 q12
                                          have q15 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((Dock.station d).k) _ (fun i => field u.d) q1 q5
                                          have q16 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q15 q7
                                          have q17 := Transfer.Prog.models_push _ (fun ρ => FinEmb u.d.K p → FinEmb ρ.1.2.K ρ.2) (Arr q3 (NF.fin (Dock.station d).k (std p))) _ (Transfer.Prog.read PUnit.{1} (fun ρ =>
                                            FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) Transfer.Prog.empty q13 q14) _ (fun i v => v) q16 (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q1)
                                          have q18 := Transfer.Prog.tr_readProp _ (fun ρ => Function.Bijective ρ.2) _ _ q17
                                          exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); exact Function.bijective_id)

def house : Venue u.d.K d.station.curve where
  has := u.has
  panels p := (u.allocation d h p).choose.panels
  red a p v U := by
    have card : Fintype.card (FinEmb u.d.K p) = Module.finrank ℚ u.d.K := by
      simp [FinEmb, Embeddings.card]
    rw [← card]
    exact Venue.room (u.has p) (u.allocation d h p).choose_spec a U v

def book (hist : History d.station.toTrial) : Play where
  toSetup := u
  dock := d
  history := hist
  venue := u.house d h
  match_mask p v _ _ hs hm := by
    have eq : fin u.d p v = u.order p (std v) := by
      unfold fin order
      (suffices q0 : v = (fun v => v) v from (by
          set_option backward.isDefEq.respectTransparency false in
          have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
          have q2 := Transfer.Prog.rep_read _ _ _ _ _ (fin._proof_1 u.d p v) _ q1
          let q3 := fixed (FinEmb u.d.K p)
          let q4 := NF.fin (nf u.d) (std p)
          let q5 := Arr q3 q4
          have q6 := @Transfer.tr_std ShelfModel.Stage.first Type (FinEmb u.d.K p)
          have q7 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q3 _ (fun i => FinEmb u.d.K p) q1 q6
          have q8 := @Transfer.tr_std ShelfModel.Stage.first StationField (field u.d)
          have q9 := Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ (nf u.d) _ (fun i => field u.d) q1 q8
          have q10 := @Transfer.tr_std ShelfModel.Stage.first Nat.Primes p
          have q11 := Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q9 q10
          have q12 := Transfer.Prog.rep_readType _ (fun ρ => FinEmb ρ.1.2.K ρ.2) _ _ q11
          have q13 := Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4 _ (fun i => FinEmb (field u.d).K p) q7 q12
          have q14 := Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13
          have q15 := Transfer.Prog.fits _ (fun ρ => FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) _ q5 _ q1 q14
          let q16 := Transfer.Prog.read PUnit.{1} (fun ρ => FinEmb u.d.K p → FinEmb u.d.K p) (fun ρ v => v) Transfer.Prog.empty q5 q15
          have q17 := Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q3 q4 q16 (std v)) _ (@Transfer.Prog.models_push _ _ _ q3 _ _ _ _ (@Transfer.Prog.models_push _ _ _ q5 _ q16 _ _ q13 (@Transfer.Prog.rep_read _
            (PUnit.{1}) _ _ _ q5 q15 _ q1)) (@Transfer.tr_std _ _ v))
          have q18 := Transfer.tr_eq _ _ _ (ieval q16 (std v)) _ _ q2 q17
          exact Transfer.finish _ _ q18 (fun (q19 : ShelfModel.Sample) => q0))); rfl
    rw [eq]
    exact (u.allocation d h p).choose_spec.masks hs hm v

end OAI.NumberTheory.ShaFiniteness.Init.Setup

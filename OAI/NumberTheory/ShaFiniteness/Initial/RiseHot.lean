-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rise
public import OAI.NumberTheory.RankCircuits.Rectangle.Fly

/-!
# Station hot factorisations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Slot) (p : Nat.Primes)

def mint (p : Nat.Primes) (d : ℝ) : u.d.Bop := u.d.lift (u.d.pow p d)

theorem mint_rat (d : ℝ) : (u.mint p d).Rat := fun _ => Op.rat_qpow ..

def Flies (m n : Mode) (T : u.d.Bop) : Prop :=
  u.z.FliesB s (std p) m n (u.sendB T)

theorem flies_mint (m : Mode) {d : ℝ} (hd : 0 ≤ d) :
    u.Flies s p m m (u.mint p d) := by
  rw [Flies, mint, Setup.sendB_lift]
  exact (u.send_ok (Op.good_qpow _ _ hd).integral).flies ..

def Plain (m : Mode) : Prop := m = .canon ∨ m = .sep

theorem valid {m : Mode} (hm : Plain m) : u.z.Valid m := by
  rcases hm with rfl|rfl
  exact u.z.valid_canon
  exact u.z.valid_sep

theorem sub {m : Mode} (hm : Plain m) :
    u.z.Sub s (std p) m .sep := by
  rcases hm with rfl|rfl
  exact u.z.sub_shape (Mode.shape_min _) (by simp) _ _
  exact u.z.sub_refl ..

theorem flies_to {m : Mode} (hm : Plain m) {T}
    (h : u.Flies s p m m T) : u.Flies s p m .sep T :=
  u.z.flies_to_sub (u.sub s p hm) h

theorem flies_from {m : Mode} (hm : Plain m) {T}
    (h : u.Flies s p .sep .sep T) : u.Flies s p m .sep T :=
  u.z.flies_from_sub h (u.sub s p hm)

theorem flies_sep {T : u.d.Bop} (h : ∀ v : FinEmb u.d.K p, T.IntegralAt v) :
    u.Flies s p .sep .sep T :=
  u.z.flies_sep (u.atPrime_ok h) le_rfl le_rfl le_rfl s

theorem flies_clear {T : u.d.Bop} (h : T.Rat) :
    ∃ d, 0 ≤ d ∧ u.Flies s p .sep .sep (u.mint p d * T) := by
  obtain ⟨d,hd,g⟩ := u.clear p h
  exact ⟨d,hd,u.flies_sep s p g⟩

def Preserves (m : Mode) (T : u.d.Bop) (v : FinEmb u.d.K p) : Prop :=
  T.IntegralAt v ∧ (m = .canon → T.BlockConst v)

theorem flies_preserves {m : Mode} (hm : Plain m) {T v} (h : u.Preserves p m T v) :
    u.z.Flies s (std p) m m (u.part v T) := by
  rcases hm with rfl|rfl
  · refine u.z.flies_coherent (u.part_ok h.1) ?_ le_rfl le_rfl s
    have a := u.part_coherent (h.2 rfl)
    (suffices q0 : ∀ (capture capture_1 : Type) (capture_2 : FinEmb (field u.d).K p → Gal((field u.d).K/ℚ) → Matrix (capture × capture_1) (capture × capture_1) (field u.d).K), (∀ (w : FinEmb (field u.d).K p) (g : Gal((field u.d).K/ℚ))
       (σ : Gal((field u.d).K/ℚ)), IsInertia w g → capture_2 w (g * σ) = capture_2 w σ) → ∀ (v : FinEmb (field u.d).K p) (g : Gal((field u.d).K/ℚ)) (σ : Gal((field u.d).K/ℚ)), IsInertia v g → capture_2 v (g * σ) = capture_2 v σ from (by
        set_option backward.isDefEq.respectTransparency false in
        let q4 := GermKit.U.standard Type
        let q5 := u.toSetup
        let q8 := Setup.params q5
        let q9 := q8.k
        have q21 := NF.Gal._proof_1 (⟨PUnit.unit, field q5.d⟩)
        let q30 := Setup.part q5 v T
        have q34 := @NumberField.to_charZero _ _ (Script.numberField q5.d)
        have q35 := Script.numberField q5.d
        let q42 := (z u).toParams
        have q59 := fun (q1 : ShelfModel.Stage) => have q10 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => field q5.d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField
          (field q5.d)) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) (fixed Nat.Primes) _ (std p) _ (fun i => p) q10 (@Transfer.tr_std q1 Nat.Primes p) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ =>
          FinEmb ρ.1.2.K ρ.2) _ _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.fin q9 (std p)) _ (fun i => FinEmb (field q5.d).K p) (@Transfer.Prog.models_empty q1) q12 :);
          have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (NF.Gal q9) _ (fun i => Gal((field q5.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ q10) :); have q57 := (fun
          (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5.h.I q2) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q55 := (fun (q6 : ShelfModel.Sample → Type)
          (q7 : Rep q1 q5.d.S q6) => have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.d.S _ q6 q14 q7 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _
          (fun ρ => Type) q4 _ q8.L _ (fun i => q2 i × q6 i) (@Transfer.Prog.models_empty q1) q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.L _ (fun i => q2 i × q6 i) q17 q16 :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q9 _ (fun i => field q5.d) q18 (@Transfer.tr_std q1 StationField (field q5.d)) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ =>
          Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q19 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.mat q8) _ (fun i => Matrix (q2 i × q6 i) (q2 i × q6 i) (field q5.d).K) q22 q20 :);
          have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Params.branch q8) _ (fun i => Gal((field q5.d).K/ℚ) → Matrix (q2 i × q6 i) (q2 i × q6 i)
          (field q5.d).K) q13 q24 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q25 :); have q53 := (fun (q27 : Reidx q1) (q28 : (i : ShelfModel.Sample) → FinEmb (field q5.d).K p → Gal((field q5.d).K/ℚ) → Matrix
          (q2 (q27.run i) × q6 (q27.run i)) (q2 (q27.run i) × q6 (q27.run i)) (field q5.d).K) (q29 : Rep q27.stage q30 q28) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2 (q27.run i))
          (@Transfer.Prog.models_empty q27.stage) (Rep.reidx q3 q27) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.d.S _ (fun i => q6 (q27.run i)) q31 (Rep.reidx q7 q27) :); have q33 := (Transfer.Prog.models_push _
          (fun ρ => FinEmb (field q5.d).K p → Gal((field q5.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2) (field q5.d).K) (Params.localMat q8 (std p)) _ q30 _ q28 q32 q29 :); have q36 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (w : FinEmb
          (field q5.d).K p) (g : Gal((field q5.d).K/ℚ)) (σ : Gal((field q5.d).K/ℚ)), IsInertia w g → ρ.2 w (g * σ) = ρ.2 w σ) _ _ q33 :); have q52 := (fun (q37 : Reidx q27.stage) (q38 : ∀ (i : ShelfModel.Sample) (w : FinEmb
          (field q5.d).K p) (g : Gal((field q5.d).K/ℚ)) (σ : Gal((field q5.d).K/ℚ)), IsInertia w g → q28 (q37.run i) w (g * σ) = q28 (q37.run i) w σ) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2
          (q27.run (q37.run i))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx q3 q27) q37) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.d.S _ (fun i => q6 (q27.run (q37.run i))) q39 (Rep.reidx
          (Rep.reidx q7 q27) q37) :); have q41 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q40 :); have q43 := (@Transfer.tr_std q37.stage StationField (field q5.d) :); have q44 := (Transfer.Prog.models_push _ (fun ρ =>
          StationField) (fixed StationField) _ q42.k _ (fun i => field q5.d) (@Transfer.Prog.models_empty q37.stage) q43 :); have q45 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i => p) q44
          (@Transfer.tr_std q37.stage Nat.Primes p) :); have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42.L _ (fun i => q2 (q27.run (q37.run i)) × q6 (q27.run (q37.run i))) q45 q41 :);
          have q47 := (Transfer.Prog.models_push _ (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Gal(ρ.1.1.2.K/ℚ) → Matrix ρ.2 ρ.2 ρ.1.1.2.K) (Params.localMat q42 (std p)) _ q30 _ (fun i => q28 (q37.run i)) q46 (@Rep.reidx _ _ _ q30 q28 q29 q37) :);
          have q48 := (Transfer.Prog.tr_readProp _ (fun ρ => ∀ (v : FinEmb ρ.1.1.1.2.K ρ.1.1.2) (g : Gal(ρ.1.1.1.2.K/ℚ)) (σ : Gal(ρ.1.1.1.2.K/ℚ)), IsInertia v g → ρ.2 v (g * σ) = ρ.2 v σ) _ _ q47 :); have q50 := (fun
          (q49 : ShelfModel.Sample) => q0 _ _ _ (q38 q49) :); have q51 := (Transfer.finish (Params.Coherent q42 q30) _ q48 q50 :); (Transfer.doneBase q37.stage _ q51 :) :); (Transfer.dischargeProof _ _ _ a _ q36 q52 :) :);
          (Transfer.discharge _ _ (Params.localMat q8 (std p)) _ _ q26 q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
        exact Transfer.doneClose _ _ q59); clear a; intro capture capture capture a); exact a
  exact u.z.flies_sep (u.part_ok h.1) le_rfl le_rfl le_rfl s

theorem flies_focus {m : Mode} (hm : Plain m) (v : FinEmb u.d.K p) :
    u.z.Flies s (std p) m m (u.focus v 1) := by
  rw [←u.sendB_one]
  exact u.flies_preserves _ _ hm
    ⟨fun _ => Op.integral_one.integralAt _, fun _ _ _ _ => rfl⟩

theorem flies_factor (hs : u.z.Live s) {m : Mode} (hm : Plain m)
    {T : u.d.Bop} (h : T.Rat) {d} (hd : 0 ≤ d)
    (hc : u.Flies s p m .sep (u.mint p d * T)) {v} (hp : u.Preserves p m T v) :
    (u.playY s p m .sep (u.mint p d * T)).comp ((u.venue.panels p).proj v _) =
    (u.playY s p m .sep (u.mint p d)).comp (u.z.fly _ _ m m (u.part v T)) := by
  have hp' : u.z.Has (std p) := u.has p
  rw [u.match_mask _ _ hs (u.valid hm),
    show u.z.mask (point (fin u.d p v)) = u.focus v 1 by (suffices q0 : ∀ (capture : Type), ∀ (x16 : Type), @Eq ((@FinEmb ((field u.d).K) ((field u.d).field) p) → (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
                                                            ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
                                                            (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
                                                            ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
                                                            ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (fun (x17 : @FinEmb ((field u.d).K) ((field u.d).field) p) => @ite ((@AlgEquiv ℚ ((field u.d).K)
                                                            ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) → Matrix (capture × x16) (capture × x16)
                                                            (field u.d).K) ((fun (j : @FinEmb (field u.d).K (field u.d).field p) => @Eq (@FinEmb (field u.d).K (field u.d).field p) j v) x17) (@Classical.propDecidable ((fun (j : @FinEmb
                                                            (field u.d).K (field u.d).field p) => @Eq (@FinEmb (field u.d).K (field u.d).field p) j v) x17)) (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) → Matrix (capture × x16) (capture × x16)
                                                            (field u.d).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
                                                            ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                                            (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (@Pi.instOne (@AlgEquiv ℚ ((field u.d).K)
                                                            ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) (fun a => Matrix (capture × x16)
                                                            (capture × x16) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                                            (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                                            ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) => @Matrix.one (capture × x16) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero
                                                            ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                                            ((field u.d).K) ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) → Matrix (capture × x16) (capture × x16)
                                                            (field u.d).K) (nat_lit 0) (@Zero.toOfNat0 ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
                                                            ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                                            (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (@Pi.instZero (@AlgEquiv ℚ ((field u.d).K)
                                                            ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1 ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) (fun a => Matrix (capture × x16)
                                                            (capture × x16) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
                                                            (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
                                                            ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (Params.mask._proof_1
                                                            ⟨⟨⟨⟨PUnit.unit, field u.d⟩, p⟩, capture × x16⟩, fun j => j = v⟩))) => @Matrix.zero (capture × x16) (capture × x16) ((field u.d).K) (@MulZeroClass.toZero ((field u.d).K)
                                                            (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
                                                            ((field u.d).field))))))))))) (fun (w : @FinEmb ((field u.d).K) ((field u.d).field) p) => @ite ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring
                                                            ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
                                                            (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
                                                            ((field u.d).field.toDivisionRing) (Setup.focus._proof_2 u.toSetup)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                                            (Setup.focus._proof_2 u.toSetup))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (w = v) (Classical.propDecidable (w = v)) (@OfNat.ofNat ((@AlgEquiv ℚ ((field u.d).K)
                                                            ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                                            (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (nat_lit 1) (@One.toOfNat1 ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                                            (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x16) (capture × x16) (field u.d).K) (@Pi.instOne (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                                            (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x16) (capture × x16) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
                                                            (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra
                                                            ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
                                                            (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) => @Matrix.one (capture × x16) ((field u.d).K) (fun a b => Classical.propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
                                                            (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
                                                            ((field u.d).field)))))) ((field u.d).field.toDivisionRing.toAddGroupWithOne.toOne))))) 0) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q4 := u.toSetup
                                                             let q7 := (z u).toParams
                                                             let q8 := NF.fin q7.k (std p)
                                                             let q9 := fin q4.d p v
                                                             let q10 := point q9
                                                             let q23 := Setup.params q4
                                                             let q24 := q23.k
                                                             have q25 := NF.instOneElArrMat._proof_1 q24 (NF.Gal q24) q23.L
                                                             have q26 := NF.Gal._proof_1 (⟨PUnit.unit, field q4.d⟩)
                                                             have q30 := Setup.focus._proof_2 q4
                                                             have q43 := fun (q1 : ShelfModel.Stage) => have q14 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q7.k _ (fun i => field q4.d)
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field q4.d)) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ (std p) _ (fun i =>
                                                               p) q14 (@Transfer.tr_std q1 Nat.Primes p) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q8 _ (fun i => FinEmb (field q4.d).K p)
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field q4.d))) (@Transfer.tr_std q1 Nat.Primes p))) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
                                                               (fin._proof_1 q4.d p v) _ (@Transfer.Prog.models_empty q1) :); have q19 := (@Transfer.Prog.models_push q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2) q8
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q8) q9 (fun i => ⟨PUnit.unit, FinEmb (field q4.d).K p⟩) (fun i => v) q17 q18 :);
                                                               have q20 := (Transfer.Prog.rep_read _ _ _ _ _ (@point._proof_1 q8 q9) _ q19 :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _
                                                               (NF.Gal q24) _ (fun i => Gal((field q4.d).K/ℚ)) (@Transfer.Prog.models_empty q1) (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q24 _ _
                                                               (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 StationField (field q4.d)))) :); have q41 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q4.h.I q2) =>
                                                               have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q31 := (Transfer.Prog.models_push _
                                                               (fun ρ => Type) (GermKit.U.standard Type) _ q4.h.I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q39 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 q4.d.S q5) =>
                                                               have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q4.d.S _ q5 q11 q6 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                               ρ.1.2 × ρ.2) _ _ q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q7.L _ (fun i => q2 i × q5 i) q15 q13 :);
                                                               have q21 := (@Transfer.Prog.models_push q1 ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × Type) (fun ρ => FinEmb ρ.1.1.2.K ρ.1.2 → Prop) (IPred q8)
                                                               (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ =>
                                                               Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty q7.k) (std p)) q7.L) q10 (fun i =>
                                                               ⟨⟨⟨PUnit.unit, field q4.d⟩, p⟩, q2 i × q5 i⟩) (fun i j => j = v) q16 q20 :); have q22 := (Transfer.Prog.rep_read _ _ _ _ _ (@Params.mask._proof_2 q7 (std p) q10) _ q21 :);
                                                               have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q23.L _ (fun i => q2 i × q5 i) q27 q13 :); have q29 := (Transfer.Prog.models_push _
                                                               (fun ρ => StationField) (fixed StationField) _ q24 _ (fun i => field q4.d) q28 (@Transfer.tr_std q1 StationField (field q4.d)) :); have q32 := (Transfer.Prog.models_push _
                                                               (fun ρ => Type) (GermKit.U.standard Type) _ q4.d.S _ q5 q31 q6 :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Gal((field q4.d).K/ℚ) → Matrix (ρ.1.2 × ρ.2) (ρ.1.2 × ρ.2)
                                                               (field q4.d).K) (Params.branch q23) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Gal((field q4.d).K/ℚ) → Matrix (q2 i × q5 i) (q2 i × q5 i) (field q4.d).K) (nat_lit 1)
                                                               (@One.toOfNat1 (Gal((field q4.d).K/ℚ) → Matrix (q2 i × q5 i) (q2 i × q5 i) (field q4.d).K) (@Pi.instOne (Gal((field q4.d).K/ℚ)) (fun a => Matrix (q2 i × q5 i) (q2 i × q5 i)
                                                               (field q4.d).K) (fun (x47 : Gal((field q4.d).K/ℚ)) => @Matrix.one (q2 i × q5 i) ((field q4.d).K) (fun a b => Classical.propDecidable (a = b)) _ _)))) q32
                                                               (Transfer.Prog.rep_read _ _ _ _ _ q25 _ q29) :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (@Setup.focus._proof_1 q4 p v 1) _ q33 :); have q35 := (Transfer.tr_eq _ _
                                                               (Params.mask q7 q10) (Setup.focus q4 v 1) _ _ q22 q34 :); have q37 := (fun (q36 : ShelfModel.Sample) => q0 (q2 q36) (q5 q36) :); (Transfer.doneBase q1 _
                                                               (Transfer.finish _ _ q35 q37) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q39 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q41 :)
                                                             exact Transfer.doneClose _ _ q43); intro capture capture); rfl]
  rw [playY, playY, Plates.brY, Plates.brY]
  rw [←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep hc (u.flies_focus s p hm v)]
  rw [←u.z.fly_mul hs hp' (u.valid hm) (u.valid hm) u.z.valid_sep
    (u.flies_to s p hm (u.flies_mint s p m hd)) (u.flies_preserves s p hm hp)]
  exact congrArg _ (u.factor v h d)

end OAI.NumberTheory.ShaFiniteness.Init.Play

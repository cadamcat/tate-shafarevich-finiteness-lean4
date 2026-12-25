-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Arch.Test
public import OAI.NumberTheory.ShaAV.SF.Jets.ArchKit
public import OAI.NumberTheory.ShaAV.SF.Layout

/-!
# Operators for the archimedean tests

After `ShaFiniteness.Arch.Test`. We work with cleared matrices as in `ArchKitV`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas

namespace Jets

abbrev HPadV (dim : ℕ) (j : ℕˢ) := HFin (j ^ (dim+1)) ×ᵢ HFin j

abbrev HCoordV (u : ParamV) (d : ℕ) (j : ℕˢ) :=
  fixed (u.Grid d) ×ᵢ HPadV u.dim j

variable {u : ParamV} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance (dim : ℕ) : DecidableEq (Xtor dim) := inferInstance

def twistV (u : ParamV) (d : ℕ) [NeZero d] (j : ℕˢ) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  Op.control (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => ParamV.Grid u d × Fin ((delta% ρ.2) ^ (u.dim + 1)) × Fin (delta% ρ.2) → Gate) (fun ρ c => g (delta% c.1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ)
    (fixed ℕ) Transfer.Prog.empty j) (Arr (HCoordV u d j) (fixed Gate)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  let q6 := u.dim + 1
                  have q7 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q6 j
                  have q22 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q1)
                    (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                    (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q6 :) _ (fun i => q2 i ^ q6 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q4) :);
                    have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin (j ^ q6) :) _ (fun i => Fin (q2 i ^ q6) :)
                    (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i =>
                    Fin (q2 i)) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HPadV u.dim j) _ (fun i => Fin
                    (q2 i ^ q6) × Fin (q2 i) :) q5 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoordV u d j) _
                    (fun i => ParamV.Grid u d × Fin (q2 i ^ q6) × Fin (q2 i) :) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q16
                    (@Transfer.tr_std q1 Type Gate) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (Transfer.Prog.fits _ ((fun ρ => ParamV.Grid u d × Fin
                    (ρ.2 ^ q6) × Fin ρ.2 → Gate : ((_ : PUnit.{1}) × ℕ → Type)) :) (fun ρ c => g c.1) _ (Arr (HCoordV u d j) (fixed Gate)) _ q4 q18 :); (Transfer.doneBase q1 _ q19 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                  exact Transfer.doneClose _ _ q22)))

/-- At spectator grid index `q`, shift by the marker-dependent
coefficient times that same point `q`. -/
def gatesV (B : ArenaV u K) {M : Type} (l : LayoutV u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : u.Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (GridV.inc hd q))

namespace ArchKitV

variable {B : ArenaV u K} (J : ArchKitV B)

def torOp (d : ℕ) (j : ℕˢ) (t : u.Γ) :
    Op (HCoordV u d j) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d (delta% ρ.2)) (CoordV u d (delta% ρ.2)) ↥K) (fun ρ => J.tor d (delta% ρ.2) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j)
    (HMatrix (HCoordV u d j) (HCoordV u d j) ↥K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   let q6 := u.dim + 1
                   have q7 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q6 j
                   have q22 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q1)
                     (@Transfer.tr_std q1 Type (ParamV.Grid u d)) :); have q20 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2
                     (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q6 :) _ (fun i => q2 i ^ q6 :) (@Transfer.Prog.models_empty q1)
                     (Transfer.Prog.rep_read _ _ _ _ _ q7 _ q4) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin
                     (j ^ q6) :) _ (fun i => Fin (q2 i ^ q6) :) (@Transfer.Prog.models_empty q1) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q10 q11 :); have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (HPadV u.dim j) _ (fun i => Fin (q2 i ^ q6) × Fin (q2 i) :) q5 q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _
                     (fun ρ => Type) (GermKit.U.standard Type) _ (HCoordV u d j) _ (fun i => ParamV.Grid u d × Fin (q2 i ^ q6) × Fin (q2 i) :) (@Transfer.Prog.models_empty q1) q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type)
                     (GermKit.U.standard Type) _ (HCoordV u d j) _ (fun i => ParamV.Grid u d × Fin (q2 i ^ q6) × Fin (q2 i) :) q16 q15 :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q17 :);
                     have q19 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (CoordV u d ρ.2) (CoordV u d ρ.2) ↥K) (fun ρ => J.tor d ρ.2 t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j)
                     (HMatrix (HCoordV u d j) (HCoordV u d j) ↥K) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q18 :); (Transfer.doneBase q1 _ q19 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q20 :)
                   exact Transfer.doneClose _ _ q22)))

def formalOp (d : ℕ) (j k : ℕˢ) (axis : Fin u.dim) :
    Op (HCoordV u d j ×ᵢ HFin k) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) (CoordV u d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) ↥K) (fun ρ => J.formal d
    (delta% (delta% ρ.1).2) (delta% ρ.2) axis) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix (ProdObj (HCoordV u d j) (HFin k))
    (ProdObj (HCoordV u d j) (HFin k)) ↥K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   let q8 := GermKit.U.standard Type
                   let q10 := u.dim + 1
                   have q11 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q10 j
                   let q25 := ProdObj (HCoordV u d j) (HFin k)
                   have q34 := fun (q1 : ShelfModel.Stage) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
                     (ParamV.Grid u d)) :); have q32 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q10 :) _ (fun i => q2 i ^ q10 :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q6) :);
                     have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin (j ^ q10) :) _ (fun i => Fin (q2 i ^ q10) :)
                     (@Transfer.Prog.models_empty q1) q13 :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin j) _ (fun i => Fin (q2 i)) q14 q15 :);
                     have q17 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q16 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HPadV u.dim j) _ (fun i => Fin (q2 i ^ q10) × Fin (q2 i) :) q9 q17 :);
                     have q19 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HCoordV u d j) _ (fun i => ParamV.Grid u d × Fin (q2 i ^ q10) × Fin (q2 i) :)
                     (@Transfer.Prog.models_empty q1) q19 :); have q30 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                     have q21 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q22 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q21 :);
                     have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ (HFin k) _ (fun i => Fin (q4 i)) q20 q22 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
                     have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => (ParamV.Grid u d × Fin (q2 i ^ q10) × Fin (q2 i)) × Fin (q4 i) :) (@Transfer.Prog.models_empty q1) q24 :);
                     have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q8 _ q25 _ (fun i => (ParamV.Grid u d × Fin (q2 i ^ q10) × Fin (q2 i)) × Fin (q4 i) :) q26 q24 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                     Matrix ρ.1.2 ρ.2 ↥K) _ _ q27 :); have q29 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (CoordV u d ρ.1.2 × Fin ρ.2) (CoordV u d ρ.1.2 × Fin ρ.2) ↥K) (fun ρ => J.formal d ρ.1.2 ρ.2 axis)
                     (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix q25 q25 ↥K) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q28 :);
                     (Transfer.doneBase q1 _ q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :)
                   exact Transfer.doneClose _ _ q34)))

/-- Torsion translation test on a port. -/
def torTest (d : ℕ) [NeZero d] (j : ℕˢ) (t : u.Γ) (g : u.Grid d → Gate) :
    Op (HCoordV u d j) K Gate :=
  twistV u d j g⁻¹ * J.torOp d j t * twistV u d j g

/-- Formal test on a port paired with a probe port. -/
def formalTest (d : ℕ) [NeZero d] (j k : ℕˢ) (axis : Fin u.dim) (g : u.Grid d → Gate) :
    Op (HCoordV u d j ×ᵢ HFin k) K Gate :=
  Op.inflate hpFst (twistV u d j g⁻¹) * J.formalOp d j k axis * Op.inflate hpFst (twistV u d j g)

end ArchKitV
end Jets

open Growth

lemma SmallPort.gridV (u : ParamV) {d : ℕ} [NeZero d] {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (u.Grid d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*(2*u.dim), ?_⟩
  rw [Nat.card_eq_fintype_card, GridV.card, ← pow_mul]

lemma Sized.smallPadV {n j : ℕˢ} {x : ℝ} (h : Sized n j x) (dim : ℕ) :
    SmallPort (Jets.HPadV dim j) n := by
  refine SmallPort.prod ?_ h.small
  constructor <;> rw [hcard_hFin]
  · have hdy := h.dyadic
    (suffices q0 : ∀ {j : ℕ}, (∃ (k : ℕ), j = Nat.cast (nat_lit 2) ^ k) → ∃ (k : ℕ), j ^ (dim + OfNat.ofNat (nat_lit 1)) = Nat.cast (nat_lit 2) ^ k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q17 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (dim + 1) j
        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q9 := (fun (q4 : Obj.El (fixed ℕ)) (q5 : Reidx q1) (q6 : ShelfModel.Sample → ℕ) (q7 : Rep q5.stage q4 q6) =>
          have q8 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q4) _ (@Transfer.Prog.models_push _ _ _ _ _ q4 _ q6 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _)
          (@Transfer.tr_std _ ℕ _)) q7) :); (Transfer.tr_eq _ _ _ _ _ _ (Rep.reidx q3 q5) q8 :) :); have q10 := (@Transfer.tr_ex q1 (fixed ℕ) (fun i => ℕ) ((fun k => j = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k =>
          q2 i = Nat.cast 2 ^ k :) (@Transfer.tr_std q1 Type ℕ) q9 :); have q25 := (fun (q11 : Reidx q1) (q12 : (∀ (i : ShelfModel.Sample), ∃ k, q2 (q11.run i) = Nat.cast 2 ^ k :)) => have q21 := (fun (q13 : Obj.El (fixed ℕ))
          (q14 : Reidx q11.stage) (q15 : ShelfModel.Sample → ℕ) (q16 : Rep q14.stage q13 q15) => have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2 (q11.run (q14.run i)))
          (@Transfer.Prog.models_empty q14.stage) (Rep.reidx (Rep.reidx q3 q11) q14) :); have q19 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q13) _ (@Transfer.Prog.models_push _ _ _ _ _ q13 _ q15
          (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q14.stage) (@Transfer.tr_std _ ℕ _)) q16) :); (Transfer.tr_eq _ _ _ _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) q19 :) :);
          have q22 := (@Transfer.tr_ex q11.stage (fixed ℕ) (fun i => ℕ) ((fun k => j ^ (dim + 1) = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) (fun i k => q2 (q11.run i) ^ (dim + 1) = Nat.cast 2 ^ k :) (@Transfer.tr_std q11.stage Type ℕ) q21 :);
          have q24 := (Transfer.finish (PowTwo (j ^ (dim + 1)) :) _ q22 (fun (q23 : ShelfModel.Sample) => q0 (q12 q23)) :); (Transfer.doneBase q11.stage _ q24 :) :); (Transfer.dischargeProof _ _ _ hdy _ q10 q25 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
        exact Transfer.doneClose _ _ q28); clear j h hdy; intro j hdy)
    obtain ⟨k, hk⟩ := hdy
    exact ⟨k * (dim+1), by rw [hk, pow_mul]⟩
  · refine ⟨2 * (dim+1), ?_⟩
    have hle := h.le_sq
    (suffices q0 : ∀ {j n : ℕ}, j ≤ n ^ 2 → j ^ (dim + 1) ≤ n ^ (2 * (dim + 1)) from (by
        set_option backward.isDefEq.respectTransparency false in
        let q13 := dim + 1
        have q14 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow q13 j
        have q17 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (2 * q13) n
        have q28 := fun (q1 : ShelfModel.Stage) => have q26 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q24 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 n q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 2 n) _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 2 :) _ (fun i => q4 i ^ 2 :) q6 q8 :); have q10 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q9 :); have q23 := (fun (q11 : Reidx q1) (q12 : (∀ (i : ShelfModel.Sample), q2 (q11.run i) ≤ q4 (q11.run i) ^ 2 :)) => have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ (fun i => q2
          (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ q13 :) _ (fun i => q2 (q11.run i) ^ q13 :) (@Transfer.Prog.models_empty q11.stage)
          (Transfer.Prog.rep_read _ _ _ _ _ q14 _ q15) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q4 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q5 q11) :);
          have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ (2 * q13) :) _ (fun i => q4 (q11.run i) ^ (2 * q13) :) q16 (Transfer.Prog.rep_read _ _ _ _ _ q17 _ q18) :); have q20 := (Transfer.Prog.tr_readProp _ (fun ρ =>
          ρ.1.2 ≤ ρ.2) _ _ q19 :); have q22 := (Transfer.finish _ _ q20 (fun (q21 : ShelfModel.Sample) => q0 (q12 q21)) :); (Transfer.doneBase q11.stage _ q22 :) :); (Transfer.dischargeProof _ _ _ hle _ q10 q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q26 :)
        exact Transfer.doneClose _ _ q28); clear n j h hle; intro j n hle)
    rw [pow_mul]
    gcongr

scoped instance {j : ℕˢ} (d : ℕ) [h : Nonempty (HFin j)] :
    Nonempty (HFin (j ^ d)) := by
  (suffices q0 : ∀ {j : ℕ} [h : Nonempty (Fin j)], Nonempty (Fin (j ^ d)) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q18 := fun (q1 : ShelfModel.Stage) => have q16 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q14 := (fun (q6 : Reidx q1) (q7 : ∀ (i : ShelfModel.Sample), Nonempty (Fin (q2 (q6.run i)))) => have q8 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ j _ (fun i => q2 (q6.run i)) (@Transfer.Prog.models_empty q6.stage) (Rep.reidx q3 q6) :); have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow d j) _ q8 :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (j ^ d :) _ (fun i => q2 (q6.run i) ^ d :) (@Transfer.Prog.models_empty q6.stage) q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q10 :);
        have q13 := (Transfer.finish _ _ (Transfer.tr_nonempty (HFin (j ^ d) :) _ q11) (fun (q12 : ShelfModel.Sample) => @q0 _ (q7 q12)) :); (Transfer.doneBase q6.stage _ q13 :) :); (Transfer.dischargeProof _ _ _ h _ (Transfer.tr_nonempty
        (HFin j) _ q5) q14 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q16 :)
      exact Transfer.doneClose _ _ q18); clear j h; intro j h)
  have hj := Fin.pos_iff_nonempty.mpr h
  exact Fin.pos_iff_nonempty.mp (pow_pos hj d)

lemma ParamV.lvl_dyadic (u : ParamV) (i : u.Index) : ∃ l : ℕ, u.lvl i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadic⟩
  · exact ⟨_, u.D_dyadic⟩

end OAI.NumberTheory.ShaFiniteness

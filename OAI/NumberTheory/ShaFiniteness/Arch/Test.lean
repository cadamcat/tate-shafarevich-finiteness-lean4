-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.ActData
public import OAI.NumberTheory.ShaFiniteness.Jets.ArchKit
public import OAI.NumberTheory.ShaFiniteness.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Pas

namespace Op

variable {S : Obj.{0}} [HIdx S] {K G : Type} [Field K] [Group G]

/-- Gates controlled by the spectator value. The choice of gate should
only take standard finitely many values if the action on the register
is needed. -/
def control (g : S ⟶ᵢ fixed G) : Op S K G :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → G)) (fun ρ => Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G)) (fun
    (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) × ((delta% (delta% ρ.1).2) → G)) => @Matrix.diagonal (delta% (delta% (delta% ρ.1).1).2) (MonoidAlgebra K G) (delta% (delta% ρ.1).2) _ (fun i => MonoidAlgebra.single
    ((delta% ρ.2) i) 1)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq (delta% ρ.2)) (fun ρ => (delta% (delta% ρ.1).2) → G) (Arr S (fixed G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq (delta% ρ.2))
    (DecEqObj S) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) g) (opObj S K G) (by
      (set_option backward.isDefEq.respectTransparency false in
       rename_i qi1 qi2 qi3
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 S q2) => have q21 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run i))) (q6 : Rep q4.stage
         (I := DecEqObj S) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run i))) idxDec q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run i))
         (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed G) _ (fun i => G) q7 (@Transfer.tr_std q4.stage Type G) :);
         have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q19 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → q2 (q4.run (q10.run i)) → G) (q12 : Rep q10.stage g q11) =>
         have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q14 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj S) _ idxDec _ (fun i => q5 (q10.run i)) q13 (Rep.reidx q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → G) (Arr S
         (fixed G)) _ g _ q11 q14 q12 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ S _ (fun i => q2 (q4.run (q10.run i))) q13 (Rep.reidx (Rep.reidx q3 q4) q10) :);
         have q17 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra K G)) _ _ q16 :); have q18 := (@Transfer.Prog.fits q10.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → G)) (fun ρ =>
         Matrix ρ.1.1.2 ρ.1.1.2 (MonoidAlgebra K G)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) × (ρ.1.2 → G)) => @Matrix.diagonal ρ.1.1.2 (MonoidAlgebra K G) ρ.1.2 _ (fun i => MonoidAlgebra.single (ρ.2 i) 1))
         (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × DecidableEq ρ.2) (fun ρ => ρ.1.2 → G) (Arr S (fixed G)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => DecidableEq ρ.2) (DecEqObj S)
         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty S) idxDec) g) (opObj S K G) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q17 :);
         (Transfer.doneBase q10.stage _ q18 :) :); (Transfer.discharge _ _ (Arr S (fixed G)) _ _ q9 q19 :) :); (Transfer.discharge _ _ (DecEqObj S) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ S _ q2 (@Transfer.Prog.models_empty q1) q3)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
       exact Transfer.doneClose _ _ q25))

end Op

namespace Jets

abbrev HCoord (d : ℕ) (j : ℕˢ) := fixed (Grid d) ×ᵢ HFin j

variable {E : Geo} {u : Param} {K : Amb} [NumberField K] [IsGalois ℚ K]

open Classical in
scoped instance : DecidableEq Pt := inferInstance

def twist (d : ℕ) [NeZero d] (j : ℕˢ) (g : Grid d → Gate) :
    Op (HCoord d j) K Gate :=
  Op.control (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid d × Fin (delta% ρ.2) → Gate) (fun ρ c => g (delta% c.1)) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (Arr (HCoord d j) (fixed Gate)) (by
                 (set_option backward.isDefEq.respectTransparency false in
                  have q15 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 Type
                    (Grid d)) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                    have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q5 q6 :);
                    have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i))
                    (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q9 (@Transfer.tr_std q1 Type Gate) :);
                    have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Grid d × Fin ρ.2 → Gate) (fun ρ c => g c.1)
                    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (Arr (HCoord d j) (fixed Gate)) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q11 :); (Transfer.doneBase q1 _ q12 :) :);
                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                  exact Transfer.doneClose _ _ q15)))

/-- At spectator grid index `q`, shift by the marker-dependent
coefficient times that same point `q`. -/
def gates (B : Arena E u K) {M : Type} (l : Layout u M) {d : ℕ} (hd : d ∣ u.D)
    (β : M → ℤ) (q : Grid d) : Gate :=
  l.shift (fun m => β m • B.iso.symm (Grid.inc hd q))

namespace ArchKit

variable {B : Arena E u K} (J : ArchKit B)

def torOp (d : ℕ) (j : ℕˢ) (t : u.Γ) :
    Op (HCoord d j) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d (delta% ρ.2)) (Coord d (delta% ρ.2)) ↥K) (fun ρ => J.tor d (delta% ρ.2) t) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j)
    (HMatrix (HCoord d j) (HCoord d j) ↥K) (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   have q15 := fun (q1 : ShelfModel.Stage) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1)
                     (@Transfer.tr_std q1 Type (Grid d)) :); have q13 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q6 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q4 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q5 q6 :);
                     have q8 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i))
                     (@Transfer.Prog.models_empty q1) q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i)) q9 q8 :);
                     have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q10 :); have q12 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix (Coord d ρ.2) (Coord d ρ.2) ↥K) (fun ρ => J.tor d ρ.2 t)
                     (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) (HMatrix (HCoord d j) (HCoord d j) ↥K) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q11 :); (Transfer.doneBase q1 _ q12 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q13 :)
                   exact Transfer.doneClose _ _ q15)))

def formalOp (d : ℕ) (j k : ℕˢ) :
    Op (HCoord d j ×ᵢ HFin k) K Gate :=
  Op.ofMatrix (Transfer.Prog.read ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) (Coord d (delta% (delta% ρ.1).2) × Fin (delta% ρ.2)) ↥K) (fun ρ => J.formal d (delta% (delta% ρ.1).2)
    (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix (ProdObj (HCoord d j) (HFin k)) (ProdObj (HCoord d j) (HFin k)) ↥K)
    (by
                  (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1 qi2
                   let q17 := ProdObj (HCoord d j) (HFin k)
                   have q26 := fun (q1 : ShelfModel.Stage) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (Grid d)) _ (fun i => Grid d) (@Transfer.Prog.models_empty q1)
                     (@Transfer.tr_std q1 Type (Grid d)) :); have q24 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 j q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ j _ q2 (@Transfer.Prog.models_empty q1) q3 :);
                     have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q6 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin j) _ (fun i => Fin (q2 i)) q8 q9 :);
                     have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HCoord d j) _ (fun i => Grid d × Fin (q2 i))
                     (@Transfer.Prog.models_empty q1) q11 :); have q22 := (fun (q4 : ShelfModel.Sample → ℕ) (q5 : Rep q1 k q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 q6 q5 :);
                     have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ k _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :);
                     have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (HFin k) _ (fun i => Fin (q4 i)) q12 q14 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q15 :);
                     have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => (Grid d × Fin (q2 i)) × Fin (q4 i)) (@Transfer.Prog.models_empty q1) q16 :); have q19 := (Transfer.Prog.models_push _
                     (fun ρ => Type) (GermKit.U.standard Type) _ q17 _ (fun i => (Grid d × Fin (q2 i)) × Fin (q4 i)) q18 q16 :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥K) _ _ q19 :);
                     have q21 := (@Transfer.Prog.fits q1 ((_ : (_ : PUnit.{1}) × ℕ) × ℕ) (fun ρ => Matrix (Coord d ρ.1.2 × Fin ρ.2) (Coord d ρ.1.2 × Fin ρ.2) ↥K) (fun ρ => J.formal d ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ)
                     (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty j) k) (HMatrix q17 q17 ↥K) (fun i => ⟨⟨PUnit.unit, q2 i⟩, q4 i⟩) q7 q20 :); (Transfer.doneBase q1 _ q21 :) :);
                     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q22 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q24 :)
                   exact Transfer.doneClose _ _ q26)))

/-- Torsion translation test on a port. -/
def torTest (d : ℕ) [NeZero d] (j : ℕˢ) (t : u.Γ) (g : Grid d → Gate) :
    Op (HCoord d j) K Gate :=
  twist d j g⁻¹ * J.torOp d j t * twist d j g

/-- Formal test on a port paired with a probe port. -/
def formalTest (d : ℕ) [NeZero d] (j k : ℕˢ) (g : Grid d → Gate) :
    Op (HCoord d j ×ᵢ HFin k) K Gate :=
  Op.inflate hpFst (twist d j g⁻¹) * J.formalOp d j k * Op.inflate hpFst (twist d j g)

end ArchKit
end Jets

open Growth

lemma SmallPort.of_std (A : Type) {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, Nat.card A = 2^l) : SmallPort (fixed A) n := by
  constructor
  · (suffices q0 : ∃ (k : ℕ), Nat.card A = Nat.cast (nat_lit 2) ^ k from (by
        set_option backward.isDefEq.respectTransparency false in
        have q8 := fun (q1 : Obj.El (fixed ℕ)) (q2 : Reidx ShelfModel.Stage.first) (q3 : ShelfModel.Sample → ℕ) (q4 : Rep q2.stage q1 q3) => have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed A) _
          (fun i => A) (@Transfer.Prog.models_empty q2.stage) (@Transfer.tr_std q2.stage Type A) :); have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed A)) _ q5 :); have q7 := (Transfer.Prog.rep_read _ _ _ _ _
          (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q1) _ (@Transfer.Prog.models_push _ _ _ _ _ q1 _ q3 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q2.stage) (@Transfer.tr_std _ ℕ _)) q4) :);
          (Transfer.tr_eq _ _ (hcard (fixed A)) _ _ _ q6 q7 :)
        have q9 := @Transfer.tr_ex ShelfModel.Stage.first (fixed ℕ) (fun i => ℕ) ((fun k => hcard (fixed A) = 2 ^ k : (Obj.El (fixed ℕ) → Prop)) :) ((fun i k => Nat.card A = Nat.cast 2 ^ k : (ShelfModel.Sample → ℕ → Prop)) :)
          (@Transfer.tr_std ShelfModel.Stage.first Type ℕ) q8
        exact Transfer.finish (PowTwo (hcard (fixed A))) _ q9 (fun (q10 : ShelfModel.Sample) => q0))); exact h
  · refine ⟨1, ?_⟩
    have hle : (std (Nat.card A : ℝ) : ℝˢ) ≤ n := by (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 : (Hy ℝ) := hnatCast n
                                                      have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                      have q7 := fun (q3 : Tropic.Good q5 false false (Tropic.Step.one q5)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q3)
                                                      have q9 := Tropic.Op.subRow q5 (std (Nat.cast (Nat.card A))) q2
                                                      have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast
                                                        (Nat.card A))) fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) 3 (Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) 7 rfl rfl
                                                      have q11 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast
                                                        (Nat.card A))) fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) 1 q2 7 rfl rfl
                                                      have q12 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast
                                                        (Nat.card A))) fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) 2 (std (Nat.cast (Nat.card A))) 7 rfl rfl
                                                      have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q9)
                                                      have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                      let q23 := Tropic.Step.two q5
                                                      have q24 := @Iff.mp _ (¬Tropic.Cmp q5 q23 q2 (Tropic.Step.one q5)) (Iff.refl (¬Grow 2 q2 1)) hn
                                                      have q25 := fun (q20 : Tropic.Good q5 true true q2) => have q21 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast n) q20 :); (Tropic.Step.cmp_z _ _ _ _ q24 q21 :)
                                                      have q30 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast
                                                        (Nat.card A))) fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) 0 (Tropic.Step.one q5) 7 rfl rfl
                                                      have q33 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast (Nat.card A)))
                                                        fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                                      have q35 := fun (q1 : ¬std (Nat.cast (Nat.card A)) ≤ q2) => have q16 := (fun (q14 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2)) => q1 (@Iff.mpr _ _
                                                        (@Tropic.Op.leSub q5 _ q2) (@Tropic.Step.sign_cover q5 _ q14)) :); have q17 := (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q10 (Classical.byContradiction q16) :); have q27 := (fun
                                                        (q8 : ¬Tropic.Promo q5 true q2 (std (Nat.cast (Nat.card A)))) => have q18 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))
                                                        (@Tropic.Lin.ofNotPromo q5 _ q2 _ _ _ q12 q8) (Tropic.Pack.spot (Nat.pow 7 3)) q17 :); have q19 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q13) _ q18 :);
                                                        (Tropic.Lin.finish q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q2) (Tropic.fork q5 2 (fun h => std (Nat.cast (Nat.card A)))
                                                        fun h => Tropic.Op.sub q5 (std (Nat.cast (Nat.card A))) q2) }) true q2 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q5 _ 1 q2 7 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot (Nat.pow 7 3)))) q19 0 (@Tropic.checked q5 _ _ 7 rfl rfl) q25 :) :);
                                                        have q28 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27) :); have q29 := (Tropic.Step.cmp_link _ q23 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q24) :);
                                                        have q31 := (Tropic.Mag.weak _ _ _ q23 _ _ q12 _ _ q30 (And.left (trop_std (Nat.cast (Nat.card A)))) q29 (Tropic.Mag.rootMark q5 q23) :); have q32 := (Tropic.Mag.plus _ _ _ _ q31 _
                                                        (@Tropic.Mag.weak q5 _ q23 q23 q2 _ q11 _ _ q12 q28 (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rootMark q5 q23)) :);
                                                        have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ q30 _ _ q11 q24 q7 _ q32 q33 :); (Tropic.Mag.finish _ _ q34 :)
                                                      exact Classical.byContradiction q35)
    (suffices q0 : ∀ {n : ℕ}, LE.le (α := ℝ) (Nat.cast (Nat.card A)) (Nat.cast n) → Nat.card A ≤ n ^ OfNat.ofNat (nat_lit 1) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q23 := fun (q1 : ShelfModel.Stage) => have q4 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Nat.cast (Nat.card A))) _ (fun i => Nat.cast (Nat.card A)) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℝ
          (Nat.cast (Nat.card A))) :); have q21 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 n q2) => have q5 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ q2 (@Transfer.Prog.models_empty q1) q3 :);
          have q6 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast n) _ q5 :); have q7 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast n) _ (fun i => Nat.cast (q2 i)) q4 q6 :);
          have q8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q7 :); have q20 := (fun (q9 : Reidx q1) (q10 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (Nat.card A)) (Nat.cast (q2 (q9.run i)))) =>
          have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed A) _ (fun i => A) (@Transfer.Prog.models_empty q9.stage) (@Transfer.tr_std q9.stage Type A) :);
          have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 (fixed A)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (fixed A)) _ (fun i => Nat.card A)
          (@Transfer.Prog.models_empty q9.stage) q12 :); have q14 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ n _ (fun i => q2 (q9.run i)) (@Transfer.Prog.models_empty q9.stage) (Rep.reidx q3 q9) :);
          have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (@instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow 1 n) _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (n ^ 1 :) _ (fun i => q2 (q9.run i) ^ 1 :) q13 q15 :);
          have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q16 :); have q19 := (Transfer.finish _ _ q17 (fun (q18 : ShelfModel.Sample) => q0 (q10 q18)) :); (Transfer.doneBase q9.stage _ q19 :) :);
          (Transfer.dischargeProof _ _ _ hle _ q8 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q21 :)
        exact Transfer.doneClose _ _ q23); clear n hn hle; intro n hle)
    rw [pow_one]
    exact_mod_cast hle

lemma SmallPort.grid {d : ℕ} [NeZero d] {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ))
    (h : ∃ l : ℕ, d = 2^l) : SmallPort (fixed (Grid d)) n := by
  obtain ⟨l, rfl⟩ := h
  refine of_std _ hn ⟨l*2, ?_⟩
  rw [Nat.card_eq_fintype_card, Grid.card, pow_mul]

namespace Param

variable (u : Param)

lemma dF_dvd : u.dF ∣ u.D := by
  rw [dF_dyadic, D_dyadic, Nat.mul_comm u.t]
  exact pow_dvd_pow _ (Nat.mul_le_mul_right _ (by decide))

lemma lvl_dvd (i : u.Index) : u.lvl i ∣ u.D := by
  cases i
  · exact u.dF_dvd
  · exact dvd_refl _

lemma lvl_dyadic (i : u.Index) : ∃ l : ℕ, u.lvl i = 2^l := by
  cases i
  · exact ⟨_, u.dF_dyadic⟩
  · exact ⟨_, u.D_dyadic⟩

end Param
end OAI.NumberTheory.ShaFiniteness

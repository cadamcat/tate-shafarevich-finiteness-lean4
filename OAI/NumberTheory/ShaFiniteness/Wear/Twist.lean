-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Wear.Deck

/-!
# Applying spin
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

open Shield Pas Classical
variable (u : Play) (g : Gauge u.d)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
theorem pal_twist :
    u.sendB (g.G 0) =
      u.z.spin (u.palRot g) u.palLabel (u.palK g) * u.z.vert (u.z.front (u.palE g)) := by
  apply u.br_ext; intro σ
  rw [u.sendB_apply, u.send_pure (g.Gpure 0 σ), Gauge.G]
  unfold Gauge.Gmat palRot palLabel palK palIndex palE pal
  (suffices q0 : ∀ (capture : Type), ∀ (x5 : Type), ∀ (x6 : ℕ), ∀ (x7 : Port x5 (Fin x6)), ∀ (x8 : Finite (capture × x5)), @Eq (Matrix (capture × x5) (capture × x5) (field u.d).K) (@DFunLike.coe
     ((capture × x5 → capture × x5 → (field u.d).K) ≃ Matrix (capture × x5) (capture × x5) (field u.d).K) (capture × x5 → capture × x5 → (field u.d).K) (fun x => Matrix (capture × x5) (capture × x5) (field u.d).K) _ Matrix.of (fun
     (i : capture × x5) => fun (j : capture × x5) => @ite ((field u.d).K) (i.1 = j.1) _ (@Matrix.map x5 x5 (MonoidAlgebra u.d.K Gate) u.d.K (@Port.infM x5 (Fin x6)
     (MonoidAlgebra u.d.K Gate) x7 SubtractionMonoid.toSubNegZeroMonoid.toNegZeroClass.toZero (@Matrix.map (Fin x6) (Fin x6) u.d.K (MonoidAlgebra u.d.K Gate) (Gauge.rows (Gauge.h g σ) x6 0) (@MonoidAlgebra.single u.d.K Gate _
     (@OfNat.ofNat Gate (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))))) (fun (a : MonoidAlgebra u.d.K Gate) => @DFunLike.coe (Gate →₀ u.d.K) Gate (fun x => u.d.K) _ a.coeff (@OfNat.ofNat Gate
     (nat_lit 1) (@One.toOfNat1 Gate DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) i.2 j.2) 0)) (@HMul.hMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing)
     (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x5) (capture × x5) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x5) (capture × x5) (field u.d).K) ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x5) (capture × x5) (field u.d).K) (@instHMul ((@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) → Matrix (capture × x5) (capture × x5) (field u.d).K) (@Pi.instMul (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K)
     (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) (fun a => Matrix (capture × x5) (capture × x5) (field u.d).K) (fun (i : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field))))
     (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1
     ⟨PUnit.unit, field u.d⟩))) => @Matrix.instMulOfFintypeOfAddCommMonoid (capture × x5) ((field u.d).K) (@Fintype.ofFinite (capture × x5) (@NF.instMulElArrMatOfHFinite._proof_1 (@Sigma.mk
     ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) (@Sigma.mk
     ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (@Subtype.mk ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2)
     (@Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) (@Sigma.mk ((_ : PUnit.{1}) × Type) (fun ρ => Type) (@Sigma.mk (PUnit.{1}) (fun ρ => Type) PUnit.unit (@AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)) (@DivisionRing.toRatAlgebra
     ((field u.d).K) ((field u.d).field.toDivisionRing) (NF.Gal._proof_1 ⟨PUnit.unit, field u.d⟩)))) (capture × x5)) (field u.d)) x8) (fun (x10 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K)
     ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩, Unit⟩, fun x => Gauge.h g⟩, fun x => ()⟩, fun i => Nat.cast
     ((fun i => ((Port.sub Port.snd x7).get i).val) i)⟩))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩, Unit⟩, fun x =>
     Gauge.h g⟩, fun x => ()⟩, fun i => Nat.cast ((fun i => ((Port.sub Port.snd x7).get i).val) i)⟩)))) => @Matrix.diagonal (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K)
     (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (l : capture × x5) =>
     @HPow.hPow ((field u.d).K) ℤ ((field u.d).K) (@instHPow ((field u.d).K) ℤ (@ZPow.toPow ((field u.d).K) ((field u.d).field.toDivisionRing.toDivInvMonoid.toZPow))) ((fun x => Gauge.h g) ((fun x => ()) l) x10) ((fun i => Nat.cast
     ((fun i => ((Port.sub Port.snd x7).get i).val) i)) l)))) (fun (x10 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield
     ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K)
     ((field u.d).field.toDivisionRing) (@Params.vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩) (@Matrix.map (capture × x5) (capture × x5) ℤ
     ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe (@RingHom ℤ ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing
     ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _ (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K)
     ((field u.d).field.toCommRing))))))))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (@Params.vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K)
     (⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩) (@Matrix.map (capture × x5) (capture × x5) ℤ ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe (@RingHom ℤ ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K)
     (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _ (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing
     ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing)))))))))) => @Matrix.map (capture × x5) (capture × x5) ℤ ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe (@RingHom ℤ
     ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _
     (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))))))) (@Distrib.toMul ((field u.d).K) (@instDistribOfSemiring
     ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (@Semiring.toAddCommMonoid ((field u.d).K)
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))))) (fun (x9 : @AlgEquiv ℚ ((field u.d).K) ((field u.d).K) _
     (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring
     ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (@Params.spin._proof_3
     (⟨⟨⟨⟨⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩, Unit⟩, fun x => Gauge.h g⟩, fun x => ()⟩, fun i => Nat.cast ((fun i => ((Port.sub Port.snd x7).get i).val) i)⟩))) (@DivisionRing.toRatAlgebra ((field u.d).K)
     ((field u.d).field.toDivisionRing) (@Params.spin._proof_3 (⟨⟨⟨⟨⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩, Unit⟩, fun x => Gauge.h g⟩, fun x => ()⟩, fun i => Nat.cast ((fun i => ((Port.sub Port.snd x7).get i).val) i)⟩)))) =>
     @Matrix.diagonal (capture × x5) ((field u.d).K) (fun a b => propDecidable (a = b)) (@MulZeroClass.toZero ((field u.d).K) (@instMulZeroClassOfSemiring ((field u.d).K) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))))) (fun (l : capture × x5) => @HPow.hPow ((field u.d).K) ℤ ((field u.d).K) (@instHPow ((field u.d).K) ℤ (@ZPow.toPow
     ((field u.d).K) ((field u.d).field.toDivisionRing.toDivInvMonoid.toZPow))) ((fun x => Gauge.h g) ((fun x => ()) l) x9) ((fun i => Nat.cast ((fun i => ((Port.sub Port.snd x7).get i).val) i)) l))) (fun (x9 : @AlgEquiv ℚ ((field u.d).K)
     ((field u.d).K) _ (@DivisionSemiring.toSemiring ((field u.d).K) (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionSemiring.toSemiring ((field u.d).K)
     (@Semifield.toDivisionSemiring ((field u.d).K) (@Field.toSemifield ((field u.d).K) ((field u.d).field)))) (@DivisionRing.toRatAlgebra ((field u.d).K) ((field u.d).field.toDivisionRing) (@Params.vert._proof_2 (@Sigma.mk
     ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩) (@Matrix.map (capture × x5) (capture × x5) ℤ ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe
     (@RingHom ℤ ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x =>
     (field u.d).K) _ (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))))))) (@DivisionRing.toRatAlgebra ((field u.d).K)
     ((field u.d).field.toDivisionRing) (@Params.vert._proof_2 (@Sigma.mk ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Matrix ρ.2 ρ.2 ρ.1.2.K) (⟨⟨PUnit.unit, field u.d⟩, capture × x5⟩) (@Matrix.map (capture × x5) (capture × x5) ℤ
     ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe (@RingHom ℤ ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing
     ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _ (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K)
     ((field u.d).field.toCommRing)))))))))) => @Matrix.map (capture × x5) (capture × x5) ℤ ((field u.d).K) (Wear.E (Port.sub Port.snd x7)) (@DFunLike.coe (@RingHom ℤ ((field u.d).K) _ (@NonAssocRing.toNonAssocSemiring ((field u.d).K)
     (@NonAssocCommRing.toNonAssocRing ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing))))) ℤ (fun x => (field u.d).K) _ (@Int.castRingHom ((field u.d).K) (@NonAssocCommRing.toNonAssocRing
     ((field u.d).K) (@CommRing.toNonAssocCommRing ((field u.d).K) ((field u.d).field.toCommRing)))))) σ) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := GermKit.U.standard Type
      let q5 := u.toSetup
      let q8 := q5.d
      let q9 := q8.S
      have q20 := @instHFiniteProdObj _ _ (@instHFiniteOfHIdx q5.h.I q5.h.idx) (@instHFiniteOfHIdx q9 q8.idx)
      let q24 := (z u).toParams
      let q25 := q24.L
      let q39 := opObj q9 q8.K Gate
      let q40 := HFin g.J
      let q41 := HMatrix q40 q40 q8.K
      have q42 := @Gauge.Gmat._proof_1 q8.K q8.field g.J (std (Gauge.h g σ)) (std 0)
      let q43 := Transfer.Prog.read ((_ : (_ : (_ : PUnit.{1}) × q8.K) × ℕ) × ℕ) (fun ρ => Matrix (Fin ρ.1.2) (Fin ρ.1.2) q8.K) (fun ρ => Gauge.rows ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × q8.K) × ℕ) (fun ρ => ℕ)
        (fixed ℕ) (Transfer.Prog.push ((_ : PUnit.{1}) × q8.K) (fun ρ => ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ => q8.K) (fixed q8.K) Transfer.Prog.empty (std (Gauge.h g σ))) g.J) (std 0)) q41 q42
      let q44 : (Op q40 q8.K Gate) := Op.ofMatrix q43
      let q45 := Op.inflate g.port q44
      let q51 := (Setup.params q5).L
      let q58 := fixed StationField
      let q59 := (Setup.params q5).k
      let q62 := Params.mat (Setup.params q5)
      let q63 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q5.h.I) q9
      have q70 := fun (q30 : ShelfModel.Stage) => have q68 := (fun (q31 : ShelfModel.Sample → Type) (q32 : Rep q30 q9 q31) => have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ q31 (@Transfer.Prog.models_empty q30) q32 :);
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ q31 q33 q32 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (MonoidAlgebra q8.K Gate)) _ _ q34 :); have q67 := (fun (q36 : Reidx q30)
        (q37 : (i : ShelfModel.Sample) → Matrix (q31 (q36.run i)) (q31 (q36.run i)) (MonoidAlgebra q8.K Gate)) (q38 : Rep q36.stage q45 q37) => have q57 := (@Transfer.tr_std q36.stage StationField (field q8) :); have q65 := (fun
        (q46 : ShelfModel.Sample → Type) (q47 : Rep q36.stage q5.h.I q46) => have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ q46 (@Transfer.Prog.models_empty q36.stage) q47 :); have q49 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q8.S _ (fun i => q31 (q36.run i)) q48 (Rep.reidx q32 q36) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra q8.K Gate)) q39 _ q45 _ q37 q49 q38 :);
        have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ q46 (@Transfer.Prog.models_empty q36.stage) q47 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q31 (q36.run i)) q52
        (Rep.reidx q32 q36) :); have q54 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q46 i × q31 (q36.run i))
        (@Transfer.Prog.models_empty q36.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q46 i × q31 (q36.run i)) q55 q54 :); have q60 := (Transfer.Prog.models_push _ (fun ρ =>
        StationField) q58 _ q59 _ (fun i => field q8) q56 q57 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q60 :); have q64 := (@Transfer.Prog.fits q36.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.2 ρ.2 (MonoidAlgebra q8.K Gate)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) (field q8).K) (fun ρ => DFunLike.coe Matrix.of fun i j => if i.1 = j.1 then Matrix.map ρ.2
        (fun a => DFunLike.coe a.coeff 1) i.2 j.2 else 0) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra q8.K Gate)) q39 q63 q45) q62 (fun i => ⟨⟨⟨PUnit.unit, q46 i⟩, q31
        (q36.run i)⟩, q37 i⟩) q50 q61 :); (Transfer.doneBase q36.stage _ q64 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q36.stage (Type 1) Type) q65 :) :); (Transfer.discharge _ _ q39 _ _ q35 q67 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 1) Type) q68 :)
      have q71 := @Op.inflate._proof_1 q9 q40 q8.K Gate q8.field g.port q44
      have q77 := @Op.ofMatrix._proof_1 q40 q8.K Gate q8.field Gate.instGroup q43
      let q88 := NF.Gal q59
      let q89 := q24.k
      let q90 := NF.Gal q89
      let q91 := Arr (fixed Unit) (Arr q90 (NF.K q89))
      have q92 := palRot._proof_1 u g
      let q93 := Transfer.Prog.read PUnit.{1} (fun ρ => Unit → Script.Br q8 → q8.K) (fun ρ x => Gauge.h g) Transfer.Prog.empty q91 q92
      let q94 := Arr q25 (fixed Unit)
      have q95 := palLabel._proof_1 u
      let q96 := Transfer.Prog.read ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → Unit) (fun ρ x => ()) q63 q94 q95
      let q97 := Line q25
      let q98 := HP q25 q40
      let q99 : (NSA.Obj.El q98) := hpSub hpSnd g.port
      let q100 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q98 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) q63 g.J) q99
      have q101 := palIndex._proof_1 u g
      let q102 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) × Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2 → ℕ) (fun ρ i => (ρ.2.get i).val) q100 q97 q101
      let q103 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2 → ℕ) q97 q63 q102
      let q104 := Arr q25 (fixed ℤ)
      have q105 := palK._proof_1 u g
      let q106 := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 × ρ.2 → ℕ)) (fun ρ => ρ.1.1.2 × ρ.1.2 → ℤ) (fun ρ i => Nat.cast (ρ.2 i)) q103 q104 q105
      let q107 := Params.spin q24 q93 q96 q106
      let q108 := Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q98 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
        ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q5.h.I) q9) q99
      let q109 := zMat q25
      have q110 := palE._proof_1 u g
      let q111 := Transfer.Prog.read ((ρ : (_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) × Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) (fun ρ => Matrix (ρ.1.1.2 × ρ.1.2) (ρ.1.1.2 × ρ.1.2) ℤ) (fun ρ => Wear.E ρ.2) q108 q109 q110
      let q112 := Params.front q24 q111
      let q113 := Params.vert q24 q112
      let q114 := q107 * q113
      have q115 := NF.Gal._proof_1 (⟨PUnit.unit, field q8⟩)
      have q123 := @NF.instMulElArrMatOfHFinite._proof_2 q89 q90 _ q20 q107 q113
      have q131 := @Params.spin._proof_1 q24 (fixed Unit) q93 q96 q106
      let q149 := Arr q90 (NF.mat q89 q25 q25)
      let q151 := Params.squareInt q24 q111
      have q184 := fun (q1 : ShelfModel.Stage) => have q182 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5.h.I q2) => have q180 := (fun (q6 : ShelfModel.Sample → Type) (q7 : Rep q1 q9 q6) => have q12 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q9 _ q6 (@Transfer.Prog.models_empty q1) q7 :); have q178 := (fun (q10 : ShelfModel.Sample → ℕ) (q11 : Rep q1 g.J q10) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ q10
        (@Transfer.Prog.models_empty q1) q11 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HFin g.J) _ (fun i => Fin (q10 i)) q12 q14 :);
        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q15 :); have q176 := (fun (q17 : Reidx q1) (q18 : (i : ShelfModel.Sample) → Port (q6 (q17.run i)) (Fin (q10 (q17.run i)))) (q19 : Rep q17.stage g.port q18) =>
        have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2 (q17.run i)) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx q3 q17) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _
        (fun i => q6 (q17.run i)) q21 (Rep.reidx q7 q17) :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q22 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q17.run i) × q6
        (q17.run i)) (@Transfer.Prog.models_empty q17.stage) q23 :); have q27 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q26 :); have q174 := (fun (q28 : Reidx q17.stage) (q29 : ∀ (i : ShelfModel.Sample), Finite (q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i)))) => have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q6 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q7 q17) q28) :);
        have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q10 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q11 q17) q28) :); have q74 := (Transfer.Prog.rep_readType _
        (fun ρ => Fin ρ.2) _ _ q73 :); have q75 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => Fin (q10 (q17.run (q28.run i)))) q72 q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2)
        (HP q9 q40) _ g.port _ (fun i => q18 (q28.run i)) q75 (@Rep.reidx _ _ _ g.port q18 q19 q28) :); have q78 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => Fin (q10 (q17.run (q28.run i))))
        (@Transfer.Prog.models_empty q28.stage) q74 :); have q79 := (Transfer.Prog.models_push _ (fun ρ => q8.K) (fixed q8.K) _ (std (Gauge.h g σ)) _ (fun i => Gauge.h g σ) (@Transfer.Prog.models_empty q28.stage)
        (@Transfer.tr_std q28.stage q8.K (Gauge.h g σ)) :); have q80 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q10 (q17.run (q28.run i))) q79 (Rep.reidx (Rep.reidx q11 q17) q28) :);
        have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (std 0) _ (fun i => 0) q80 (@Transfer.tr_std q28.stage ℕ 0) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 q8.K) q41 _ q43 _ (fun i =>
        Gauge.rows (Gauge.h g σ) (q10 (q17.run (q28.run i))) 0) q78 (Transfer.Prog.rep_read _ _ _ _ _ q42 _ q81) :); have q83 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Port ρ.1.2 ρ.2) (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra q8.K Gate)) (opObj q40 q8.K Gate) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Port ρ.1.2 ρ.2) (HP q9 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q9) q40) g.port) q44 (fun i => ⟨⟨⟨PUnit.unit, q6 (q17.run (q28.run i))⟩, Fin (q10 (q17.run (q28.run i)))⟩, q18 (q28.run i)⟩) (fun i => Matrix.map (Gauge.rows
        (Gauge.h g σ) (q10 (q17.run (q28.run i))) 0) (MonoidAlgebra.single 1)) q76 (Transfer.Prog.rep_read _ _ _ _ _ q77 _ q82) :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2 (q17.run (q28.run i)))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q17) q28) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _ (fun i => q6 (q17.run (q28.run i))) q84 (Rep.reidx (Rep.reidx q7 q17) q28) :);
        have q86 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra q8.K Gate)) q39 q63 q45 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q28.run i))⟩, q6 (q17.run (q28.run i))⟩)
        (fun i => Port.infM (q18 (q28.run i)) (Matrix.map (Gauge.rows (Gauge.h g σ) (q10 (q17.run (q28.run i))) 0) (MonoidAlgebra.single 1))) q85 (Transfer.Prog.rep_read _ _ _ _ _ q71 _ q83) :); have q87 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q70) _ q86 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q88 _ (fun i => Gal((field q8).K/ℚ)) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ q58 _ q59 _ _ (@Transfer.Prog.models_empty q28.stage) (@Transfer.tr_std _ _ _))) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q9 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q17) q28)) (Rep.reidx (Rep.reidx q7 q17) q28))) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q2 (q17.run (q28.run i)) × q6
        (q17.run (q28.run i))) q117 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ q9 _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q28.stage) (Rep.reidx
        (Rep.reidx q3 q17) q28)) (Rep.reidx (Rep.reidx q7 q17) q28))) :); have q119 := (@Transfer.tr_std q28.stage StationField (field q8) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => StationField) q58 _ q59 _ (fun i =>
        field q8) q118 q119 :); have q121 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.2.K) _ _ q120 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q62 _ (fun i => Matrix (q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) q116 q121 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q90 _ (fun i => Gal((field q8).K/ℚ))
        (@Transfer.Prog.models_empty q28.stage) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q58 _ q89 _ _ (@Transfer.Prog.models_empty q28.stage) q119)) :); have q125 := (Transfer.Prog.models_push _
        (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q3 q17) q28) :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q6
        (q17.run (q28.run i))) q125 (Rep.reidx (Rep.reidx q7 q17) q28) :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2
        (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) q124 q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => StationField) q58 _ q89 _ (fun i => field q8) q128 q119 :);
        have q130 := (@Transfer.Prog.models_assumeProof q28.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) _ (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => StationField) q58
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q90) q25) q89) q20 (fun i => ⟨⟨⟨PUnit.unit, Gal((field q8).K/ℚ)⟩, q2 (q17.run (q28.run i)) × q6
        (q17.run (q28.run i))⟩, field q8⟩) q29 q129 :); have q132 := (Transfer.Prog.models_push _ (fun ρ => StationField) q58 _ q24.k _ (fun i => field q8) (@Transfer.Prog.models_empty q28.stage) q119 :);
        have q133 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24.L _ (fun i => q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) q132 q127 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (fixed Unit) _
        (fun i => Unit) q133 (@Transfer.tr_std q28.stage Type Unit) :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ q92 _ (@Transfer.Prog.models_empty q28.stage) :); have q136 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.2 → Gal(ρ.1.1.2.K/ℚ) → ρ.1.1.2.K) q91 _ q93 _ (fun i x => Gauge.h g) q134 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2) q94 _ q96 _ (fun i x => ()) q136
        (@Transfer.Prog.rep_read _ _ _ _ q63 q94 q95 _ q85) :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSnd._proof_1 q5.h.I q9) _ q126 :); have q139 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q25 _ (fun i => q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q127 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q9 _ (fun i => q6 (q17.run (q28.run i))) q139 (Rep.reidx
        (Rep.reidx q7 q17) q28) :); have q141 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => Fin (q10 (q17.run (q28.run i)))) q140 q74 :); have q142 := (@Transfer.Prog.models_push q28.stage
        ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q25 q9) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q9) q40) hpSnd (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))⟩, q6 (q17.run (q28.run i))⟩, Fin (q10 (q17.run
        (q28.run i)))⟩) (fun i => Port.snd) q141 q138 :); have q143 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.1.2 ρ.1.2) (HP q9 q40) _ g.port _ (fun i => q18 (q28.run i)) q142 (@Rep.reidx _ _ _ g.port q18 q19 q28) :);
        have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpSub._proof_1 q25 q9 q40 hpSnd g.port) _ q143 :); have q145 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q10 (q17.run (q28.run i))) q85 (Rep.reidx
        (Rep.reidx q11 q17) q28) :); have q146 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × ℕ) (fun ρ => Port (ρ.1.1.2 × ρ.1.2) (Fin ρ.2)) q98 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ℕ) (fixed ℕ) q63 g.J) q99 (fun i => ⟨⟨⟨PUnit.unit, q2 (q17.run (q28.run i))⟩, q6 (q17.run (q28.run i))⟩, q10 (q17.run (q28.run i))⟩) (fun i => Port.sub Port.snd (q18
        (q28.run i))) q145 q144 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 × ρ.2 → ℕ) q97 _ q102 _ (fun i i_1 => ((Port.sub Port.snd (q18 (q28.run i))).get i_1).val) q85
        (Transfer.Prog.rep_read _ _ _ q100 _ q101 _ q146) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.1.2 → ℤ) q104 _ q106 _ (fun i i_1 => Nat.cast ((Port.sub Port.snd (q18 (q28.run i))).get i_1).val) q137
        (Transfer.Prog.rep_read _ _ _ q103 _ q105 _ q147) :); have q150 := (@Transfer.Prog.models_push q28.stage ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ =>
        ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q149 (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun ρ => Finite ρ.1.2) (HFinite q25) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
        (fun ρ => StationField) q58 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q90) q25) q89) q20) q107 (fun i =>
        ⟨⟨⟨⟨PUnit.unit, Gal((field q8).K/ℚ)⟩, q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))⟩, field q8⟩, q29 i⟩) (fun (i : ShelfModel.Sample) => fun (x127 : Gal((field q8).K/ℚ)) => @Matrix.diagonal (q2 (q17.run (q28.run i)) × q6
        (q17.run (q28.run i))) ((field q8).K) (fun a b => propDecidable (a = b)) _ (fun (l : q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) => @HPow.hPow ((field q8).K) ℤ ((field q8).K) _ (Gauge.h g x127) (Nat.cast ((Port.sub Port.snd
        (q18 (q28.run i))).get l).val))) q130 (Transfer.Prog.rep_read _ _ _ _ _ q131 _ q148) :); have q152 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ g.J _ (fun i => q10 (q17.run (q28.run i)))
        (@Transfer.Prog.models_empty q28.stage) (Rep.reidx (Rep.reidx q11 q17) q28) :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q5.h.I _ (fun i => q2 (q17.run (q28.run i))) q152 (Rep.reidx (Rep.reidx q3 q17) q28) :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q8.S _ (fun i => q6 (q17.run (q28.run i))) q153 (Rep.reidx (Rep.reidx q7 q17) q28) :); have q155 := (@Transfer.Prog.models_push q28.stage
        ((_ : (_ : (_ : PUnit.{1}) × ℕ) × Type) × Type) (fun ρ => Port (ρ.1.2 × ρ.2) (Fin ρ.1.1.2)) q98 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × ℕ) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty g.J) q5.h.I) q9) q99 (fun i => ⟨⟨⟨PUnit.unit, q10 (q17.run (q28.run i))⟩, q2 (q17.run (q28.run i))⟩, q6 (q17.run (q28.run i))⟩) (fun i => Port.sub Port.snd
        (q18 (q28.run i))) q154 q144 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q24.L _ (fun i => q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (@Transfer.Prog.models_empty q28.stage) q127 :);
        have q157 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.2 ρ.2 ℤ) q109 _ q111 _ (fun i => Wear.E (Port.sub Port.snd (q18 (q28.run i)))) q156 (Transfer.Prog.rep_read _ _ _ q108 _ q110 _ q155) :);
        have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.squareInt._proof_1 q24 q111) _ q157 :); have q159 := (Transfer.Prog.models_push _ (fun ρ => StationField) q58 _ q24.k _ (fun i => field q8) q156 q119 :);
        have q160 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × Type) × StationField) (fun ρ => Matrix ρ.1.2 ρ.1.2 ℤ) (Params.intSquare q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => StationField) q58
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q25) q89) q151 (fun i => ⟨⟨PUnit.unit, q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))⟩, field q8⟩) (fun i => Wear.E (Port.sub Port.snd (q18
        (q28.run i)))) q159 q158 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.fromInt._proof_1 q24 q151) _ q160 :); have q162 := (@Transfer.Prog.models_push q28.stage ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ =>
        Matrix ρ.2 ρ.2 ρ.1.2.K) (Params.mat q24) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) q58 Transfer.Prog.empty q89) q25) q112 (fun i =>
        ⟨⟨PUnit.unit, field q8⟩, q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))⟩) (fun i => Matrix.map (Wear.E (Port.sub Port.snd (q18 (q28.run i)))) (DFunLike.coe (Int.castRingHom (field q8).K))) q133 q161 :);
        have q163 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.vert._proof_1 q24 q112) _ q162 :); have q164 := (@Transfer.Prog.models_push q28.stage
        ((ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) × (ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K)) (fun ρ => ρ.1.1.1.1.2 → Matrix ρ.1.1.1.2 ρ.1.1.1.2 ρ.1.1.2.K) q149
        (Transfer.Prog.push { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 } (fun (ρ : { ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) =>
        ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) q149 (Transfer.Prog.assumeProof ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) (fun (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField) => Finite ρ.1.2)
        (HFinite q25) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) => StationField) q58 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun (ρ : (_ : PUnit.{1}) × Type) => Type) q4
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Type) q4 Transfer.Prog.empty q90) q25) q89) q20) q107) q113 (fun (i : ShelfModel.Sample) => @Sigma.mk
        ({ ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × StationField // Finite ρ.1.2 }) (fun ρ => ρ.1.1.1.2 → Matrix ρ.1.1.2 ρ.1.1.2 ρ.1.2.K) (⟨⟨⟨⟨PUnit.unit, Gal((field q8).K/ℚ)⟩, q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i))⟩, field q8⟩, q29 i⟩) (fun (x141 : Gal((field q8).K/ℚ)) => @Matrix.diagonal (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) ((field q8).K) (fun a b => propDecidable (a = b)) _ (fun (l : q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) => @HPow.hPow ((field q8).K) ℤ ((field q8).K) _ (Gauge.h g x141) (Nat.cast ((Port.sub Port.snd (q18 (q28.run i))).get l).val)))) (fun i x => Matrix.map (Wear.E (Port.sub Port.snd (q18
        (q28.run i)))) (DFunLike.coe (Int.castRingHom (field q8).K))) q150 q163 :); have q165 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr q88 q62) _ q114 _ (fun (i : ShelfModel.Sample) => @HMul.hMul
        (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i)))
        (field q8).K) (@instHMul (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (@Pi.instMul (Gal((field q8).K/ℚ)) (fun a => Matrix (q2
        (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (fun (x142 : Gal((field q8).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q17.run (q28.run i)) × q6
        (q17.run (q28.run i))) ((field q8).K) (Fintype.ofFinite (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i)))) _ _))) (fun (x142 : Gal((field q8).K/ℚ)) => @Matrix.diagonal (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i)))
        ((field q8).K) (fun a b => propDecidable (a = b)) _ (fun (l : q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) => @HPow.hPow ((field q8).K) ℤ ((field q8).K) _ (Gauge.h g x142) (Nat.cast ((Port.sub Port.snd (q18
        (q28.run i))).get l).val))) (fun x => Matrix.map (Wear.E (Port.sub Port.snd (q18 (q28.run i)))) (DFunLike.coe (Int.castRingHom (field q8).K)))) q122 (Transfer.Prog.rep_read _ _ _ _ _ q123 _ q164) :);
        have q166 := (Transfer.Prog.rep_read _ _ _ _ _ (Setup.br._proof_1 q5 σ) _ (@Transfer.Prog.models_empty q28.stage) :); have q167 := (@Transfer.Prog.models_push q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2))
        (fun ρ => ρ.1.1.2) q88 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q88 q62) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q4 Transfer.Prog.empty q88) q62) q114) (Setup.br q5 σ) (fun (i : ShelfModel.Sample) => @Sigma.mk ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (⟨⟨PUnit.unit, Gal((field q8).K/ℚ)⟩, Matrix (q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K⟩) (@HMul.hMul (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run
        (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K)
        (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (@instHMul (Gal((field q8).K/ℚ) → Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (field q8).K) (@Pi.instMul (Gal((field q8).K/ℚ)) (fun a => Matrix (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) (q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i))) (field q8).K) (fun (x144 : Gal((field q8).K/ℚ)) => @Matrix.instMulOfFintypeOfAddCommMonoid (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) ((field q8).K) (Fintype.ofFinite (q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i)))) _ _))) (fun (x144 : Gal((field q8).K/ℚ)) => @Matrix.diagonal (q2 (q17.run (q28.run i)) × q6 (q17.run (q28.run i))) ((field q8).K) (fun a b => propDecidable (a = b)) _ (fun (l : q2 (q17.run (q28.run i)) × q6 (q17.run
        (q28.run i))) => @HPow.hPow ((field q8).K) ℤ ((field q8).K) _ (Gauge.h g x144) (Nat.cast ((Port.sub Port.snd (q18 (q28.run i))).get l).val))) (fun x => Matrix.map (Wear.E (Port.sub Port.snd (q18 (q28.run i)))) (DFunLike.coe
        (Int.castRingHom (field q8).K))))) (fun i => σ) q165 q166 :); have q168 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q88 q62 q114 (Setup.br q5 σ)) _ q167 :); have q169 := (Transfer.tr_eq _ _ _ (ieval q114
        (Setup.br q5 σ)) _ _ q87 q168 :); have q172 := (fun (q170 : ShelfModel.Sample) => q0 _ _ (q10 (q17.run (q28.run q170))) (q18 (q28.run q170)) (q29 q170) :); (Transfer.doneBase q28.stage _ (Transfer.finish _ _ q169 q172) :) :);
        (Transfer.dischargeProof _ _ _ (id q20) _ (Transfer.tr_fact (IsHFinite q25) _ q27) q174 :) :); (Transfer.discharge _ _ (HP q9 (HFin g.J)) _ _ q16 q176 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q1 Type ℕ) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q182 :)
      exact Transfer.doneClose _ _ q184); intro capture capture capture capture capture)
  simp only [Pi.mul_apply]
  rw [Wear.twist,Port.infM_subport]
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Port.infM,Port.vary,Port.Fiber,Port.snd]
  split_ifs <;> simp

end OAI.NumberTheory.ShaFiniteness.Init.Play

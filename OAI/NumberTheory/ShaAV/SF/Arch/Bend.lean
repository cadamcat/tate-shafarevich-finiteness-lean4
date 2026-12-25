-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Arch.Frame
public import OAI.NumberTheory.ShaFiniteness.Arch.Prism

/- Modified from ShaFiniteness.Arch.Bend; see also credits in ShaFiniteness. -/

/-!
# Bending cuts split by place
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA NumberField OAI.NumberTheory.HeckeWeil.AR Stage Obj Paint

variable {u : ParamV} {D : ActDataV u} {d : ℕ}

namespace FrameV

variable (F : FrameV D d) (g : u.Grid d → Gate)

lemma bend_block (i) :
    F.bend g * Op.block F.point i = Op.gate (g i) * Op.block F.point i := by
  classical
  rw [bend, ← Op.control_const, gates]
  obtain ⟨p,_⟩ := F
  dsimp only
  (suffices q0 : ∀ (capture : Type), ∀ (x10 : Fintype capture), ∀ (x11 : DecidableEq capture), ∀ (x12 : capture → ParamV.Grid u d), @Eq (Matrix capture capture (MonoidAlgebra (↥D.K) Gate)) (@HMul.hMul (Matrix capture capture (MonoidAlgebra
     (↥D.K) Gate)) (Matrix capture capture (MonoidAlgebra (↥D.K) Gate)) (Matrix capture capture (MonoidAlgebra (↥D.K) Gate)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture (MonoidAlgebra (↥D.K) Gate) _
     (@Distrib.toMul (MonoidAlgebra (↥D.K) Gate) (@instDistribOfSemiring (MonoidAlgebra (↥D.K) Gate) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (@Matrix.diagonal capture (MonoidAlgebra (↥D.K) Gate) _ _ (fun
     (x13 : capture) => @MonoidAlgebra.single ↥D.K Gate _ ((g ∘ x12) x13) (@OfNat.ofNat ↥D.K (nat_lit 1) (@One.toOfNat1 ↥D.K (@AddMonoidWithOne.toOne ↥D.K _))))) (@Matrix.diagonal capture (MonoidAlgebra (↥D.K) Gate) _ _ (fun
     (x13 : capture) => @ite (MonoidAlgebra (↥D.K) Gate) ((fun x => x12 x = i) x13) (Classical.propDecidable ((fun x => x12 x = i) x13)) (@OfNat.ofNat (MonoidAlgebra (↥D.K) Gate) (nat_lit 1) (@One.toOfNat1 (MonoidAlgebra (↥D.K) Gate)
     (@MonoidAlgebra.one ↥D.K Gate _ DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) 0))) (@HMul.hMul (Matrix capture capture (MonoidAlgebra (↥D.K) Gate)) (Matrix capture capture (MonoidAlgebra (↥D.K) Gate)) (Matrix capture capture
     (MonoidAlgebra (↥D.K) Gate)) (@Matrix.instHMulOfFintypeOfMulOfAddCommMonoid capture capture capture (MonoidAlgebra (↥D.K) Gate) _ (@Distrib.toMul (MonoidAlgebra (↥D.K) Gate) (@instDistribOfSemiring (MonoidAlgebra
     (↥D.K) Gate) MonoidAlgebra.ring.toSemiring)) MonoidAlgebra.ring.toAddCommMonoid) (@Matrix.diagonal capture (MonoidAlgebra (↥D.K) Gate) _ _ (fun (x13 : capture) => @MonoidAlgebra.single ↥D.K Gate _ ((fun x => g i) x13)
     (@OfNat.ofNat ↥D.K (nat_lit 1) (@One.toOfNat1 ↥D.K (@AddMonoidWithOne.toOne ↥D.K _))))) (@Matrix.diagonal capture (MonoidAlgebra (↥D.K) Gate) _ _ (fun (x13 : capture) => @ite (MonoidAlgebra (↥D.K) Gate) ((fun x => x12 x = i) x13)
     (Classical.propDecidable ((fun x => x12 x = i) x13)) (@OfNat.ofNat (MonoidAlgebra (↥D.K) Gate) (nat_lit 1) (@One.toOfNat1 (MonoidAlgebra (↥D.K) Gate)
     (@MonoidAlgebra.one ↥D.K Gate _ DivisionMonoid.toDivInvOneMonoid.toInvOneClass.toOne))) 0))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q4 := D.toSpectator
      let q5 := q4.S
      let q18 := Arr q5 (fixed (ParamV.Grid u d))
      let q19 := Arr q5 (fixed Gate)
      have q20 := @gates._proof_1 u D d ({ point := p, raw := qi1 }) g
      let q21 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Gate) (fun ρ => g ∘ ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) q18
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5) p) q19 q20
      let q22 : (Op q5 (↥D.K) Gate) := Op.control q21
      have q23 := @HMatrix.mul._proof_1 q5 q5 q5 (MonoidAlgebra (↥D.K) Gate) MonoidAlgebra.ring.toSemiring q4.idx q22 (Op.block p i)
      have q28 := @Op.control._proof_1 q5 q4.idx ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q21
      let q32 := HMatrix q5 q5 (MonoidAlgebra (↥D.K) Gate)
      let q33 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q5
      have q35 := @Op.block._proof_1 q5 (ParamV.Grid u d) p i
      let q36 := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ParamV.Grid u d)) (fun ρ => ρ.1.2 → Prop) (fun ρ x => ρ.2 x = i) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ParamV.Grid u d) q18 q33 p)
        (IPred q5) q35
      have q37 := @Op.mask._proof_1 q5 ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q4.idx q36
      have q49 := fun (q40 : ShelfModel.Stage) => have q47 := (fun (q41 : ShelfModel.Sample → Type) (q42 : Rep q40 q5 q41) => have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ q41
        (@Transfer.Prog.models_empty q40) q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed Gate) _ (fun i => Gate) q43 (@Transfer.tr_std q40 Type Gate) :);
        have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q40 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g i) q33 q19 (fun i => ⟨PUnit.unit, q41 i⟩) q43 q45 :);
        (Transfer.doneBase q40 _ q46 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q40 (Type 1) Type) q47 :)
      have q50 := Transfer.doneClose _ _ q49
      let q51 := Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Gate) (fun ρ x => g i) q33 q19 q50
      let q52 : (Op q5 (↥D.K) Gate) := Op.control q51
      have q53 := @HMatrix.mul._proof_1 q5 q5 q5 (MonoidAlgebra (↥D.K) Gate) MonoidAlgebra.ring.toSemiring q4.idx q52 (Op.block p i)
      have q54 := @Op.control._proof_1 q5 q4.idx ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup q51
      have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 q5 q2) => have q66 := (fun (q6 : Reidx q1) (q7 : (i : ShelfModel.Sample) → Fintype (q2 (q6.run i))) (q8 : Rep q6.stage
        (I := FintObj q5) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q6.run i))) idxFin q7) => have q64 := (fun (q9 : Reidx q6.stage) (q10 : (i : ShelfModel.Sample) → DecidableEq (q2 (q6.run (q9.run i)))) (q11 : Rep q9.stage
        (I := DecEqObj q5) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q6.run (q9.run i)))) idxDec q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q6.run (q9.run i)))
        (@Transfer.Prog.models_empty q9.stage) (Rep.reidx (Rep.reidx q3 q6) q9) :); have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed (ParamV.Grid u d)) _ (fun i => ParamV.Grid u d) q12
        (@Transfer.tr_std q9.stage Type (ParamV.Grid u d)) :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q63 := (fun (q15 : Reidx q9.stage) (q16 : (i : ShelfModel.Sample) → q2 (q6.run (q9.run
        (q15.run i))) → ParamV.Grid u d) (q17 : Rep q15.stage p q16) => have q24 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q6.run (q9.run (q15.run i))))
        (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q15) :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q6.run (q9.run (q15.run i)))) q24
        (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q15) :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q5 _ (fun i => q2 (q6.run (q9.run (q15.run i)))) q25 (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q6) q9) q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj q5) _ idxFin _ (fun i => q7 (q9.run (q15.run i))) q26 (Rep.reidx (Rep.reidx q8 q9) q15) :);
        have q29 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.2) (DecEqObj q5) _ idxDec _ (fun i => q10 (q15.run i)) q24 (Rep.reidx q11 q15) :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ q20 _
        (@Transfer.Prog.models_push _ _ _ q18 _ p _ q16 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q15.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q6) q9) q15)) q17) :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Gate) q19 _ q21 _ (fun i => g ∘ q16 i) q29 q30 :); have q34 := (@Transfer.Prog.models_push q15.stage ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2)
        (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q5) (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q33 q5) q5) idxFin) q22 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run
        (q9.run (q15.run i)))⟩, q2 (q6.run (q9.run (q15.run i)))⟩, q2 (q6.run (q9.run (q15.run i)))⟩, q7 (q9.run (q15.run i))⟩) (fun i => Matrix.diagonal fun i_1 => MonoidAlgebra.single ((g ∘ q16 i) i_1) 1) q27
        (Transfer.Prog.rep_read _ _ _ _ _ q28 _ q31) :); have q38 := (Transfer.Prog.rep_read _ _ _ _ _ q37 _ (@Transfer.Prog.models_push _ _ _ _ _ q36 _ _ q29 (@Transfer.Prog.rep_read _ _ _ _ _ _ q35 _
        (@Transfer.Prog.models_push _ _ _ q18 q33 p _ q16 q24 q17))) :); have q39 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra (↥D.K) Gate)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q33 q5) q5) idxFin) q22) (Op.block p i) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run (q15.run i)))⟩, q2 (q6.run
        (q9.run (q15.run i)))⟩, q2 (q6.run (q9.run (q15.run i)))⟩, q7 (q9.run (q15.run i))⟩, Matrix.diagonal fun i_1 => MonoidAlgebra.single ((g ∘ q16 i) i_1) 1⟩) (fun (x48 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q6.run (q9.run
        (q15.run x48)))) (MonoidAlgebra (↥D.K) Gate) _ _ (fun (x49 : q2 (q6.run (q9.run (q15.run x48)))) => @ite (MonoidAlgebra (↥D.K) Gate) (q16 x48 x49 = i) (Classical.propDecidable (q16 x48 x49 = i)) 1 0)) q34 q38 :);
        have q55 := (Transfer.Prog.rep_read _ _ _ _ _ q54 _ (@Transfer.Prog.models_push _ _ _ q19 _ q51 _ _ q29 (@Transfer.Prog.rep_read _ _ _ _ q33 q19 q50 _ q24)) :); have q56 := (@Transfer.Prog.models_push q15.stage
        ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
        Fintype ρ.1.2) (FintObj q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) q33 q5) q5) idxFin) q52 (fun i => ⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run (q15.run i)))⟩, q2 (q6.run (q9.run (q15.run i)))⟩, q2 (q6.run (q9.run (q15.run i)))⟩, q7 (q9.run (q15.run i))⟩) (fun i_1 =>
        Matrix.diagonal fun i_2 => MonoidAlgebra.single (g i) 1) q27 q55 :); have q57 := (@Transfer.Prog.models_push q15.stage ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) × Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra (↥D.K) Gate)) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × Fintype ρ.1.2) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2
        (MonoidAlgebra (↥D.K) Gate)) q32 (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => Fintype ρ.1.2) (FintObj q5) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type)
        (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) q33 q5) q5) idxFin) q52) (Op.block p i) (fun i_1 => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q6.run (q9.run (q15.run i_1)))⟩, q2 (q6.run
        (q9.run (q15.run i_1)))⟩, q2 (q6.run (q9.run (q15.run i_1)))⟩, q7 (q9.run (q15.run i_1))⟩, Matrix.diagonal fun i_2 => MonoidAlgebra.single (g i) 1⟩) (fun (x48 : ShelfModel.Sample) => @Matrix.diagonal (q2 (q6.run (q9.run
        (q15.run x48)))) (MonoidAlgebra (↥D.K) Gate) _ _ (fun (x49 : q2 (q6.run (q9.run (q15.run x48)))) => @ite (MonoidAlgebra (↥D.K) Gate) (q16 x48 x49 = i) (Classical.propDecidable (q16 x48 x49 = i)) 1 0)) q56 q38 :);
        have q58 := (Transfer.tr_eq (opObj q5 (↥D.K) Gate) _ (q22 * Op.block p i) (q52 * Op.block p i) _ _ (Transfer.Prog.rep_read _ _ _ _ _ q23 _ q39) (Transfer.Prog.rep_read _ _ _ _ _ q53 _ q57) :); have q61 := (fun
        (q59 : ShelfModel.Sample) => q0 (q2 (q6.run (q9.run (q15.run q59)))) (q7 (q9.run (q15.run q59))) (q10 (q15.run q59)) (q16 q59) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q58 q61) :) :);
        (Transfer.discharge _ _ q18 _ _ q14 q63 :) :); (Transfer.discharge _ _ (DecEqObj q5) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q5 _ _ (@Transfer.Prog.models_empty _)
        (@Rep.reidx q1 _ _ _ q2 q3 q6))) q64 :) :); (Transfer.discharge _ _ (FintObj q5) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ q5 _ q2 (@Transfer.Prog.models_empty q1) q3)) q66 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q68 :)
      exact Transfer.doneClose _ _ q70); clear p; intro capture capture capture p)
  simp only [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases h : p x = i <;> simp [h]

variable [NeZero d] {S : Square D.script} (t : Tape S) [t.Register]

lemma bend_inv :
    t.act (F.bend g) * t.act (F.bend g⁻¹) = 1 := by
  rw [← t.act_mul (F.bend_good _).rat (F.bend_good _).rat, ← bend_inverse,
    Ring.mul_inverse_cancel _ (F.bend_unit _), t.act_one]

lemma bend_bijective : Function.Bijective (t.act (F.bend g)) := by
  refine Hom.bijective_of_comp ?_ (F.bend_inv g t)
  have e := F.bend_inv g⁻¹ t
  rw [inv_inv] at e
  exact e

def twist (a : D.script.R) := F.bend g⁻¹ * a * F.bend g

omit [NeZero d] in
lemma twist_block {ι : Type} (b : D.S ⟶ᵢ fixed ι) (i j) :
    F.twist g (Op.block b i * F.raw * Op.block b j) = Op.block b i * F.test g * Op.block b j := by
  have hi : Commute (F.bend g⁻¹) (Op.block b i) := F.bend_commute g⁻¹ _
  have hj : Commute (F.bend g) (Op.block b j) := F.bend_commute g _
  simp only [twist,test,mul_assoc,hi.left_comm,hj.eq]

lemma gap_twist {a : D.script.R} (ha : a.Rat D.n) (X Y : t.Cut) :
    gap ((t.act (F.twist g a)).map X) Y =
      gap ((t.act a).map ((t.act (F.bend g)).map X)) ((t.act (F.bend g)).map Y) := by
  rw [← Hom.gap_map_eq (F.bend_bijective g t).1,twist,
    t.act_mul ((F.bend_good _).rat.mul ha) (F.bend_good _).rat,
    t.act_mul (F.bend_good _).rat ha,
    ← Hom.mul_map, ← mul_assoc, ← mul_assoc,bend_inv,one_mul,Hom.mul_map]

end FrameV

namespace Canvas

variable [NeZero d] {S : Square D.script} {t : Tape S} [t.Register]
    [IsTotallyComplex D.script.K] {n : ℕ} {w : ℝ} (c : Canvas t n w)
    (F : FrameV D d) (g : u.Grid d → Gate)

lemma bend_meshV (z) :
    t.act (F.bend g) * (c.mesh F.point).e z =
      (c.mesh F.point).e z * t.act (Op.gate (g z.2)) := by
  rw [← (c.gate_commute_mesh ..).eq]
  have e : (c.mesh F.point).e z = t.act (Op.block F.point z.2) * c.prism.e z.1 :=
    (c.prism_commute_block F.point z.1 z.2).eq
  rw [e, ← mul_assoc, ← mul_assoc,
    ← t.act_mul (F.bend_good _).rat (Op.rat_block ..),
    F.bend_block, t.act_mul (Op.rat_gate _) (Op.rat_block ..)]

lemma bend_glueV {X} (hx : ∀ v, t.Cheap (X v)) (hs : ∀ v, t.Sp (X v)) :
    (t.act (F.bend g)).map (c.prism.blocks.glue X) =
      (c.mesh F.point).blocks.glue (fun z => t.motion (g z.2) (X z.1)) := by
  have h : (c.mesh F.point).blocks.glue (fun z => X z.1) = c.prism.blocks.glue X :=
    c.prism.joint_glue _ _ (fun v => c.stable_prism (hx v) (hs v) _)
      (fun v _ => hs v (Op.good_block ..) (Op.pure_block ..))
  have he z := c.stable_mesh F.point (hx _) (hs _) z (X := X z.1)
  rw [← h, (c.mesh F.point).glue_map he, Hom.map_iSup, (c.mesh F.point).glue_map ?_]
  · refine iSup_congr fun z => ?_
    rw [← Hom.mul_map, c.bend_meshV, Hom.mul_map, t.motion_apply]
  · intro z
    rw [t.motion_apply]
    exact (he z).map (c.gate_commute_mesh ..).symm.eq

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Jets.Turn
public import OAI.NumberTheory.ShaAV.SF.Jets.Compare
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/- Modified from ShaFiniteness.Jets.Extras; see also credits in ShaFiniteness. -/

/-!
## Lifting auxiliary matrices from finite comparisons

The low rank survives passage to the full spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

namespace WorkshopV
variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

section
variable {A : Obj.{0}} [HIdx A] {p : HP D.S A} {B : HMatrix A A D.K}

def short (ε : ℝ) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  @Transfer.Prog.readProp ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × Matrix
    (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K) => @LE.le ℝ _ (@Nat.cast ℝ _ (@Matrix.rank (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) K (delta% (delta% ρ.1).2) _ (delta% ρ.2))) (@HMul.hMul ℝ ℝ ℝ _ ε
    (@Nat.cast ℝ _ (@Fintype.card (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => Matrix (delta% (delta% ρ.1).2) (delta% (delta% ρ.1).2) K)
    (HMatrix A A K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) B)

lemma mount_rank {ε : ℝ} (h : short ε B) (hε : 0 ≤ ε) :
    (mount D.script p B).rank ≤ ε := by
  rw [mount_apply,Op.rank_inflate]
  refine ((Op.rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  have e : (Op.ofMatrix B : Op A D.K Gate).matrix = B := Op.matrix_ofMatrix B
  (suffices q0 : ∀ {A : Type} (capture : Fintype A) {B : Matrix A A ↥D.K}, Nat.cast (Matrix.rank B) ≤ ε * Nat.cast (Fintype.card A) → (Matrix.map (Matrix.map B (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra
     (↥D.K) Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) = B → Nat.cast (Matrix.rank (Matrix.map (Matrix.map B (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActDataV.script D).K Gate) =>
     DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1)))) / Nat.cast (Nat.card A) ≤ ε from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q13 := HMatrix A A ↥D.K
      have q20 := @Op.matrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup (Op.ofMatrix B)
      have q22 := @Op.ofMatrix._proof_1 A ↥D.K Gate (IntermediateField.toField D.K) Gate.instGroup B
      let q28 := @hnatCast ℝ _ (@Op.rawRank A ((ActDataV.script D).K) Gate _ _ _ (Op.ofMatrix B))
      have q29 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q28 (hnatCast (hcard A))
      have q30 := @hnatCast._proof_1 ℝ Real.instNatCast (Op.rawRank (G := Gate) (Op.ofMatrix B))
      have q31 := @Op.rawRank._proof_1 A ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup qi1 (Op.ofMatrix B)
      have q32 := @Op.ofMatrix._proof_1 A ((ActDataV.script D).K) Gate ((ActDataV.script D).field) Gate.instGroup B
      have q57 := fun (q1 : ShelfModel.Stage) => have q55 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q53 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i))
        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run i)) q7 (Rep.reidx q3 q4) :);
        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q8 :); have q52 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q10.run i))) (q2 (q4.run (q10.run i))) ↥D.K)
        (q12 : Rep q10.stage B q11) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :);
        have q15 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run i)) q14 (Rep.reidx q6 q10) :); have q16 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.1.2 ↥D.K) q13 _ B _ q11 q15 q12 :); have q17 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × Matrix ρ.1.2 ρ.1.2 ↥D.K) => @LE.le ℝ _ (@Nat.cast ℝ _
        (@Matrix.rank ρ.1.1.2 ρ.1.1.2 ↥D.K ρ.1.2 _ ρ.2)) (@HMul.hMul ℝ ℝ ℝ _ ε (@Nat.cast ℝ _ (@Fintype.card ρ.1.1.2 ρ.1.2)))) _ _ q16 :); have q51 := (fun (q18 : Reidx q10.stage) (q19 : ∀ (i : ShelfModel.Sample), Nat.cast (Matrix.rank (q11
        (q18.run i))) ≤ ε * Nat.cast (Fintype.card (q2 (q4.run (q10.run (q18.run i)))))) => have q21 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q18.run i))))
        (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ q22 _ (@Transfer.Prog.models_push _ _ _ q13 _ B _ _ q21
        (@Rep.reidx _ q13 _ B q11 q12 q18)) :); have q24 := (@Transfer.Prog.models_push q18.stage ((_ : PUnit.{1}) × Type) (fun ρ => Matrix ρ.2 ρ.2 (MonoidAlgebra (↥D.K) Gate)) (opObj A (↥D.K) Gate) (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) (GermKit.U.standard Type) Transfer.Prog.empty A) (Op.ofMatrix B) (fun i => ⟨PUnit.unit, q2 (q4.run (q10.run (q18.run i)))⟩) (fun i => Matrix.map (q11 (q18.run i)) (MonoidAlgebra.single 1)) q21 q23 :);
        have q25 := (Transfer.tr_eq _ _ (Op.matrix (G := Gate) (Op.ofMatrix B)) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q24) (@Rep.reidx _ q13 _ B q11 q12 q18) :); have q50 := (fun (q26 : Reidx q18.stage)
        (q27 : ∀ (i : ShelfModel.Sample), (Matrix.map (Matrix.map (q11 (q18.run (q26.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (↥D.K) Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1))) = q11
        (q18.run (q26.run i))) => have q33 := (Transfer.Prog.rep_read _ _ _ _ _ q32 _ (@Transfer.Prog.models_push _ _ _ _ _ B _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _ (@Transfer.Prog.models_empty q26.stage)
        (@Rep.reidx _ _ _ A _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q26)) (@Rep.reidx _ q13 _ B _ (@Rep.reidx _ q13 _ B q11 q12 q18) q26)) :); have q34 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q18) q26 :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q10.run (q18.run (q26.run i))))) (@Transfer.Prog.models_empty q26.stage) q34 :); have q36 := (Transfer.Prog.models_push _
        (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q10.run (q18.run (q26.run i)))) q35 (Rep.reidx (Rep.reidx (Rep.reidx q6 q10) q18) q26) :); have q37 := (@Transfer.Prog.models_push q26.stage
        ((ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) (fun ρ => Matrix ρ.1.2 ρ.1.2 (MonoidAlgebra (ActDataV.script D).K Gate)) (opObj A (ActDataV.script D).K Gate) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype ρ.2)
        (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) (Op.ofMatrix B) (fun i => ⟨⟨PUnit.unit, q2 (q4.run (q10.run (q18.run (q26.run i))))⟩, q5 (q10.run (q18.run
        (q26.run i)))⟩) (fun i => Matrix.map (q11 (q18.run (q26.run i))) (MonoidAlgebra.single 1)) q36 q33 :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (Op.rawRank (G := Gate) (Op.ofMatrix B)) _ (fun
        (i : ShelfModel.Sample) => Matrix.rank (Matrix.map (Matrix.map (q11 (q18.run (q26.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActDataV.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat
        (nat_lit 1)))) (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q31 _ q37) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q28 _ (fun (i : ShelfModel.Sample) => Nat.cast (Matrix.rank
        (Matrix.map (Matrix.map (q11 (q18.run (q26.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra (ActDataV.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1)))))
        (@Transfer.Prog.models_empty q26.stage) (Transfer.Prog.rep_read _ _ _ _ _ q30 _ q38) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 A) _ q35 :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _
        (hcard A) _ (fun i => Nat.card (q2 (q4.run (q10.run (q18.run (q26.run i)))))) (@Transfer.Prog.models_empty q26.stage) q40 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard A)) _ q41 :);
        have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard A)) _ (fun i => Nat.cast (Nat.card (q2 (q4.run (q10.run (q18.run (q26.run i))))))) q39 q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (q28 / hnatCast (hcard A)) _ (fun (i : ShelfModel.Sample) => Nat.cast (Matrix.rank (Matrix.map (Matrix.map (q11 (q18.run (q26.run i))) (MonoidAlgebra.single (OfNat.ofNat (nat_lit 1)))) fun (a : MonoidAlgebra
        (ActDataV.script D).K Gate) => DFunLike.coe a.coeff (OfNat.ofNat (nat_lit 1)))) / Nat.cast (Nat.card (q2 (q4.run (q10.run (q18.run (q26.run i))))))) (@Transfer.Prog.models_empty q26.stage)
        (Transfer.Prog.rep_read _ _ _ _ _ q29 _ q43) :); have q45 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std ε) _ (fun i => ε) q44 (@Transfer.tr_std q26.stage ℝ ε) :); have q46 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q45 :); have q48 := (fun (q47 : ShelfModel.Sample) => q0 _ (q19 (q26.run q47)) (q27 q47) :); (Transfer.doneBase q26.stage _ (Transfer.finish _ _ q46 q48) :) :); (Transfer.dischargeProof _ _ _ e _ q25 q50 :) :);
        (Transfer.dischargeProof _ _ _ h _ q17 q51 :) :); (Transfer.discharge _ _ q13 _ _ q9 q52 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2
        (@Transfer.Prog.models_empty q1) q3)) q53 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q55 :)
      exact Transfer.doneClose _ _ q57); rename_i qc0; clear A qc0 p B mount_rank h e; intro A capture B h e)
  rw [e,Nat.card_eq_fintype_card]
  by_cases hz : Fintype.card A = 0
  · simp [hz,hε]
  · exact (div_le_iff₀ (by positivity)).mpr h

lemma turn_low (h : short (tinyV u) B) (r : (mount D.script p B).Rat D.n) :
    Low D.n (tinyV u) (W.turn l S i (mount D.script p B)) :=
  ⟨_,_,_,(W.bend_inv_good l S i).rat,r,(W.bend_good l S i).rat,mount_pure,
    mount_rank h (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := HeckeWeil.Money.Translate.rdiv 1 (ParamV.P u ^ (20 * Param.A) :)
                      have q3 := HeckeWeil.Money.Translate.rpowN (ParamV.P u) (20 * Param.A)
                      have q4 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 19) (HeckeWeil.Money.NormLemma.qp_nat 1999)
                      have q5 := HeckeWeil.Money.NormLemma.qp_mul 19 0 1999 0 39999 0 rfl
                      have q6 := HeckeWeil.Money.NormLemma.tr _ (Nat.cast 20 * Nat.cast 2000) _ (HeckeWeil.Money.Translate.nmul 20 Param.A) (HeckeWeil.Money.NormLemma.tr _ _ _ q4 q5)
                      have q7 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ParamV.P u)) q6
                      have q8 := HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 39999
                      have q9 := HeckeWeil.Money.NormLemma.tr _ _ _ q3 (HeckeWeil.Money.NormLemma.tr _ _ _ q7 q8)
                      have q10 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q9)
                      have q11 := HeckeWeil.Money.NormLemma.ti1' ((ParamV.P u ^ 40000)⁻¹ :)
                      have q12 := HeckeWeil.Money.NormLemma.tr _ _ _ q2 (HeckeWeil.Money.NormLemma.tr _ _ _ q10 q11)
                      have q13 := HeckeWeil.Money.Translate.r_le _ (tinyV u) _ _ (HeckeWeil.Money.NormLemma.rr 0) q12
                      have q15 := HeckeWeil.Money.DB.invSame (ParamV.P u ^ 40000 :)
                      have q16 := HeckeWeil.Money.DB.Same.nn q15 (HeckeWeil.Money.DB.evenNN (ParamV.P u) 20000)
                      have q17 := fun (q1 : ¬0 ≤ tinyV u) => have q14 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q13 q1) :); (HeckeWeil.Money.badPair _ _ q14 q16 :)
                      exact byContradiction q17)),rfl⟩

lemma mount_plain {a : ℝˢ} (h : HTag B a) (hu : (@Transfer.Prog.readProp (@Sigma ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype
  (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)))) (fun
  (ρ : @Sigma ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix
  (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)))) => @IsUnit (@Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@Semiring.toMonoid (@Matrix (delta% (delta% (delta% (delta% ρ.1).1).1).2)
  (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@Matrix.semiring (delta% (delta% (delta% (delta% ρ.1).1).1).2) (@Subtype ℂ (fun (x : ℂ) =>
  @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@DivisionSemiring.toSemiring (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@Semifield.toDivisionSemiring (@Subtype ℂ (fun
  (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@Field.toSemifield (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x)) (@IntermediateField.toField ℚ ℂ _ _
  (@DivisionRing.toRatAlgebra ℂ _ (by
                                                    (set_option backward.isDefEq.respectTransparency false in
                                                     exact Complex.instCharZero))) D.K)))) (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% ρ.1).2))) (delta% ρ.2)) (@Transfer.Prog.push ((ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) × DecidableEq (delta% (delta% ρ.1).2)) => @Matrix (delta% (delta% (delta% ρ.1).1).2) (delta% (delta% (delta% ρ.1).1).2) (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (@HMatrix A A (@Subtype ℂ (fun (x : ℂ) => @Membership.mem ℂ Amb (@SetLike.instMembership Amb ℂ _) D.K x))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × Fintype (delta% ρ.2)) (fun ρ => DecidableEq (delta% (delta% ρ.1).2)) (DecEqObj A) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Fintype (delta% ρ.2)) (FintObj A) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty A) idxFin) idxDec) B))) (ha : a ≼ (D.n:ℝˢ)) :
    Plain D.n p (mount D.script p B) := by
  refine ⟨mount_on,mount_pure,h.rat ha p,?_⟩
  apply IsUnit.map
  rw [isUnit_iff_exists]
  (suffices q0 : ∀ {x11 : Type}, ∀ (capture : Fintype x11), ∀ (x13 : DecidableEq x11), ∀ {x14 : Matrix x11 x11 ↥D.K}, (IsUnit x14) → @Exists (Matrix x11 x11 (ActDataV.script D).K) (fun (b : Matrix x11 x11 (ActDataV.script D).K) => @And (@Eq
     (Matrix x11 x11 (ActDataV.script D).K) (@HMul.hMul (Matrix x11 x11 (ActDataV.script D).K) (Matrix x11 x11 (ActDataV.script D).K) (Matrix x11 x11 (ActDataV.script D).K) _ x14 b) (@OfNat.ofNat (Matrix x11 x11 (ActDataV.script D).K)
     (nat_lit 1) (@One.toOfNat1 (Matrix x11 x11 (ActDataV.script D).K) (@Matrix.one x11 ((ActDataV.script D).K) _ instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne))))
     (@Eq (Matrix x11 x11 (ActDataV.script D).K) (b * x14) (@OfNat.ofNat (Matrix x11 x11 (ActDataV.script D).K) (nat_lit 1) (@One.toOfNat1 (Matrix x11 x11 (ActDataV.script D).K) (@Matrix.one x11
     ((ActDataV.script D).K) _ instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne))))) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1
      let q16 := HMatrix A A ↥D.K
      let q29 := HMatrix A A (ActDataV.script D).K
      have q40 := @HMatrix.instOneElOfZero._proof_1 A ((ActDataV.script D).K) qi1 instMulZeroClassOfSemiring.toZero Field.toSemifield.toDivisionSemiring.toNonAssocSemiring.toAddCommMonoidWithOne.toOne
      have q59 := fun (q1 : ShelfModel.Stage) => have q57 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 A q2) => have q55 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Fintype (q2 (q4.run i))) (q6 : Rep q4.stage
        (I := FintObj A) (α := fun (i : ShelfModel.Sample) => Fintype (q2 (q4.run i))) idxFin q5) => have q53 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → DecidableEq (q2 (q4.run (q7.run i)))) (q9 : Rep q7.stage
        (I := DecEqObj A) (α := fun (i : ShelfModel.Sample) => DecidableEq (q2 (q4.run (q7.run i)))) idxDec q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i)))
        (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run i))) q10 (Rep.reidx
        (Rep.reidx q3 q4) q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q11 :); have q52 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → Matrix (q2 (q4.run (q7.run (q13.run i)))) (q2
        (q4.run (q7.run (q13.run i)))) ↥D.K) (q15 : Rep q13.stage B q14) => have q17 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run i))))
        (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.2) (FintObj A) _ idxFin _ (fun i => q5 (q7.run (q13.run i))) q17 (Rep.reidx
        (Rep.reidx q6 q7) q13) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => DecidableEq ρ.1.2) (DecEqObj A) _ idxDec _ (fun i => q8 (q13.run i)) q18 (Rep.reidx q9 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) q16 _ B _ q14 q19 q15 :); have q21 := (Transfer.Prog.tr_readProp _ (fun (ρ : (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × Fintype ρ.2) × DecidableEq ρ.1.2) × Matrix ρ.1.1.2 ρ.1.1.2 ↥D.K) => @IsUnit
        (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Semiring.toMonoid (Matrix ρ.1.1.1.2 ρ.1.1.1.2 ↥D.K) (@Matrix.semiring ρ.1.1.1.2 ↥D.K _ ρ.1.1.2 ρ.1.2)) ρ.2) _ _ q20 :); have q51 := (fun (q22 : Reidx q13.stage)
        (q23 : ∀ (i : ShelfModel.Sample), IsUnit (q14 (q22.run i))) => have q24 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q7) q13) q22 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _
        (fun i => q2 (q4.run (q7.run (q13.run (q22.run i))))) (@Transfer.Prog.models_empty q22.stage) q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run
        (q22.run i))))) q25 q24 :); have q27 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) _ _ q26 :); have q46 := (fun (q28 : Obj.El q29) (q30 : Reidx q22.stage) (q31 : (i : ShelfModel.Sample) → Matrix
        (q2 (q4.run (q7.run (q13.run (q22.run (q30.run i)))))) (q2 (q4.run (q7.run (q13.run (q22.run (q30.run i)))))) (ActDataV.script D).K) (q32 : Rep q30.stage q28 q31) => have q33 := (@HMatrix.mul._proof_1 A A A
        ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring qi1 B q28 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q22.run
        (q30.run i)))))) (@Transfer.Prog.models_empty q30.stage) (@Rep.reidx _ _ _ A _ q24 q30) :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q22.run
        (q30.run i)))))) q34 (Rep.reidx q24 q30) :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ A _ (fun i => q2 (q4.run (q7.run (q13.run (q22.run (q30.run i)))))) q35 (Rep.reidx q24 q30) :);
        have q37 := (Transfer.Prog.models_push _ (fun ρ => Fintype ρ.1.2) (FintObj A) _ idxFin _ (fun i => q5 (q7.run (q13.run (q22.run (q30.run i))))) q36 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q6 q7) q13) q22) q30) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q29 _ B _ (fun i => q14 (q22.run (q30.run i))) q37 (@Rep.reidx _ q16 _ B _
        (@Rep.reidx _ q16 _ B q14 q15 q22) q30) :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 (ActDataV.script D).K) q29 _ q28 _ q31 q38 q32 :); have q41 := (Transfer.Prog.rep_read _ _ _ _ _ q40 _
        (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q34 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q9 q13) q22) q30)) :); have q42 := (Transfer.tr_eq _ _ (B * q28) _ _ _ (Transfer.Prog.rep_read _ _ _ _ _ q33 _ q39) q41 :);
        have q43 := (@HMatrix.mul._proof_1 A A A ((ActDataV.script D).K) Field.toSemifield.toDivisionSemiring.toSemiring qi1 q28 B :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ q43 _ (@Transfer.Prog.models_push _ _ _ q29 _ B _ _
        (@Transfer.Prog.models_push _ _ _ q29 _ q28 _ q31 q37 q32) (@Rep.reidx _ q16 _ B _ (@Rep.reidx _ q16 _ B q14 q15 q22) q30)) :); (Transfer.tr_and _ _ _ _ q42 (Transfer.tr_eq _ _ (q28 * B) _ _ _ q44 q41) :) :);
        have q47 := (@Transfer.tr_ex q22.stage q29 (fun i => Matrix (q2 (q4.run (q7.run (q13.run (q22.run i))))) (q2 (q4.run (q7.run (q13.run (q22.run i))))) (ActDataV.script D).K) (fun b => B * b = 1 ∧ b * B = 1) (fun i b => q14
        (q22.run i) * b = 1 ∧ b * q14 (q22.run i) = 1) q27 q46 :); have q49 := (fun (q48 : ShelfModel.Sample) => q0 _ _ (q23 q48) :); (Transfer.doneBase q22.stage _ (Transfer.finish _ _ q47 q49) :) :);
        (Transfer.dischargeProof _ _ _ hu _ q21 q51 :) :); (Transfer.discharge _ _ q16 _ _ q12 q52 :) :); (Transfer.discharge _ _ (DecEqObj A) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ A _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ A q2 q3 q4))) q53 :) :); (Transfer.discharge _ _ (FintObj A) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ A _ q2
        (@Transfer.Prog.models_empty q1) q3)) q55 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q57 :)
      exact Transfer.doneClose _ _ q59); rename_i qc0; clear A qc0 p B mount_plain h hu; intro A capture capture B hu)
  exact isUnit_iff_exists.mp hu

end

lemma both_on (B) : OnPort W.port (mount D.script (W.both i) B) := by
  obtain ⟨p,hp⟩ := W.both_inside i
  rw [hp]
  exact OnPort.larger mount_on

lemma both_ne {B} {x y g} (h : (mount D.script (W.both i) B).coeff x y g ≠ 0) :
    B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y)) ≠ 0 := by
  rw [mount_coeff h,both_apply,both_apply] at h
  exact h

abbrev LeafOp (D : ActDataV u) (s : ℝ) (i : u.Index) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

def sided {i} (B : LeafOp D s i) : Prop :=
  Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy
    (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
    (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
    (delta% (delta% ρ.1).2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% (delta% ρ.1).2) * (s * ParamV.L u ^ 2)))), (delta% ρ.2) x y ≠ 0 → Raw.Edge x y) (Transfer.Prog.push ((_ : PUnit.{1}) × ℕ) (fun ρ => Matrix ((ParamV.Grid u
    (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u
    (ParamV.lvl u i) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (delta% ρ.2) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (delta% ρ.2) * (s * ParamV.L u ^ 2)))) ↥D.K) (LeafOp D s i)
    (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty (delta% D.toSpectator.2)) B)

lemma sided_turn {B : LeafOp D s i} (hb : sided B) :
    W.turn l S i (mount D.script (W.both i) B) = mount D.script (W.both i) B := by
  refine W.turn_fixed l S i mount_pure (fun _ _ _ h => ?_)
  have k := W.both_ne i h
  (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy
                                    (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
                                    (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K}, (∀ (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), B x y ≠ 0 → Raw.Edge x y) → ∀ (capture_1 : Type)
     (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i)))) (x : capture_1) (capture_3 : Port capture_1 (Fin
     (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) (x_1 : capture_1), ¬B (capture_2.get x, capture_3.get x) (capture_2.get x_1, capture_3.get x_1) = 0 → (capture_2.get x).1 = (capture_2.get x_1).1 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 _
      let q4 := D.n
      let q6 := GermKit.U.standard Type
      let q7 := fixed (ParamV.Grid u (ParamV.lvl u i))
      let q9 := ParamV.j u q4 s i
      have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
      let q14 := q9 ^ (u.dim + 1)
      let q17 := HFin q14
      let q19 := HFin q9
      let q22 := HPadV u.dim q9
      let q25 := StationV u q4 s i
      let q30 := ProbeV u q4 s
      have q39 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q40 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q39)
      have q41 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q40
      have q42 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q41
      let q48 := D.S
      let q67 := HP q48 q25
      let q68 := station W i
      let q85 := ProdObj q25 q30
      let q86 := hpGet q68
      let q87 := ieval q86 qi1
      let q88 := hpGet (probe W)
      let q89 := ieval q88 qi1
      let q90 := ipair q87 q89
      let q91 := ieval q86 qi2
      let q92 := ieval q88 qi2
      let q93 := ipair q91 q92
      have q94 := @HMatrix.entry._proof_1 q85 q85 ((ActDataV.script D).K) B q90 q93
      let q120 := Arr q48 q25
      let q162 := ProdObj q7 q22
      have q187 := fun (q1 : ShelfModel.Stage) => have q5 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q1) q5 :); have q185 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))
        (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q18
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q27 :); have q29 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q28 :);
        have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q30 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q26 q29 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q31 :);
        have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s i) _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s i) _ (fun i_1 =>
        (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) q33 q32 :);
        have q35 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q34 :); have q183 := (fun (q36 : Reidx q1) (q37 : ((i_1 : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2
        (q36.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast (q2 (q36.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K :))
        (q38 : Rep q36.stage B q37) => have q43 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast ρ.1.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))), ρ.2 x y ≠ 0 → Raw.Edge x y : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q37
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q36)) q38) :); have q182 := (fun (q44 : Reidx q36.stage) (q45 : (∀ (i_1 : ShelfModel.Sample) (x y : (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run
        (q44.run i_1))) * (s * ParamV.L u ^ 2)))), q37 (q44.run i_1) x y ≠ 0 → Raw.Edge x y :)) => have q50 := (@Transfer.tr_std q44.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q51 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q44.stage) q50 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q36.run (q44.run i)))
        (@Transfer.Prog.models_empty q44.stage) (Rep.reidx (Rep.reidx q3 q36) q44) :); have q53 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q44.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 =>
        upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q44.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q54) :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Fin ρ.2) _ _ q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) :)
        (@Transfer.Prog.models_empty q44.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i))) q57
        (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q36.run (q44.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i)) :) q51 q59 :); have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :);
        have q180 := (fun (q46 : ShelfModel.Sample → Type) (q47 : Rep q44.stage q48 q46) => have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ q46 (@Transfer.Prog.models_empty q44.stage) q47 :);
        have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q36.run (q44.run i_1))) * ParamV.jScale u s i)) :) q49 q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q62 :); have q179 := (fun (q64 : Reidx q44.stage) (q65 : ((i_1 : ShelfModel.Sample) → Port (q46
        (q64.run i_1)) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run i_1)))) * ParamV.jScale u s i))) :)) (q66 : Rep q64.stage q68 q65) => have q177 := (fun (q69 : Reidx q64.stage) (q70 : (i : ShelfModel.Sample) → q46 (q64.run (q69.run i))) (q71 : Rep q69.stage qi1 q70) =>
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ (fun i => q46 (q64.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q47 q64) q69) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q36) q44) q64) q69)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (ParamV.k u q4 s) _ (fun i => upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run i))))) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q69.stage) q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q30 _ (fun i => Fin (upDy (Nat.cast (q2 (q36.run
        (q44.run (q64.run (q69.run i))))) * (s * ParamV.L u ^ 2))) :) q72 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q76 :); have q176 := (fun (q78 : Reidx q69.stage)
        (q79 : ((i : ShelfModel.Sample) → Port (q46 (q64.run (q69.run (q78.run i)))) (Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run i)))))) * (s * ParamV.L u ^ 2)))) :)) (q80 : Rep q78.stage (probe W) q79) =>
        have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q47 q64) q69) q78 :); have q113 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q37 q38 q44) q64) q69) q78 :); have q175 := (fun (q82 : Reidx q78.stage)
        (q83 : (i : ShelfModel.Sample) → q46 (q64.run (q69.run (q78.run (q82.run i))))) (q84 : Rep q82.stage qi2 q83) => have q95 := (@Transfer.tr_std q82.stage Type (ParamV.Grid u (ParamV.lvl u i)) :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q82.stage) q95 :); have q97 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q36) q44) q64) q69) q78) q82 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i)))))))
        (@Transfer.Prog.models_empty q82.stage) q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 =>
        upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q82.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _
        (fun i_1 => upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q82.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q100) :);
        have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q82.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) :) q96 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q82.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q30 _ (fun i => Fin (upDy
        (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i))))))) * (s * ParamV.L u ^ 2))) :) q108 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty q82.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q98))) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q109 :);
        have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q85 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q82.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q85 _ (fun i_1 => (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2))) :) q111 q110 :); have q114 := (Transfer.Prog.models_push _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85 (ActDataV.script D).K) _ B _ (fun i => q37 (q44.run (q64.run (q69.run (q78.run (q82.run i)))))) q112 (Rep.reidx q113 q82) :); have q115 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q48 _ (fun i => q46 (q64.run (q69.run (q78.run (q82.run i))))) (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q81 q82) :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 =>
        ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i)) :) q115 q107 :); have q117 := (Rep.reidx (@Rep.reidx _ q67 _ q68 _ (@Rep.reidx _ q67 _ q68 q65 q66 q69) q78) q82 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) q67 _ q68 _ (fun i => q65 (q69.run (q78.run (q82.run i)))) q116 q117 :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q48 q25 q68) _ q118 :); have q121 := (@Transfer.Prog.models_push q82.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q120 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q48) q25) q86 ((fun i_1 =>
        ⟨⟨PUnit.unit, q46 (q64.run (q69.run (q78.run (q82.run i_1))))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run
        (q82.run i_1)))).get) q116 q119 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ qi1 _ (fun i => q70 (q78.run (q82.run i))) q121 (Rep.reidx (Rep.reidx q71 q78) q82) :);
        have q123 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q25 q86 qi1) _ q122 :); have q124 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q30) q87 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2
        (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run
        (q82.run i_1)))) q109 q123 :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q30 _ (fun i => Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i))))))) * (s * ParamV.L u ^ 2))) :) q115
        (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q82.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q98))) :);
        have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q48 q30 (probe W)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q125 (@Rep.reidx _ _ _ _ q79 q80 q82)) :); have q127 := (@Transfer.Prog.models_push q82.stage
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q48 q30) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q48) q30) q88 ((fun i =>
        ⟨⟨PUnit.unit, q46 (q64.run (q69.run (q78.run (q82.run i))))⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q79 (q82.run i)).get) q125 q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ qi1 _
        (fun i => q70 (q78.run (q82.run i))) q127 (Rep.reidx (Rep.reidx q71 q78) q82) :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q30 q88 qi1) _ q128 :); have q130 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q30) q87) q89 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (q65 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q79
        (q82.run i)).get (q70 (q78.run (q82.run i)))) q124 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q30 q87 q89) _ q130 :); have q132 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85
        (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q85) q85) B) q90 ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run
        (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, q37 (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1)))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i_1 => ((q65 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1))), (q79
        (q82.run i_1)).get (q70 (q78.run (q82.run i_1))))) q114 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ qi2 _ q83 q121 q84 :); have q134 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q48 q25 q86 qi2) _ q133 :); have q135 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q30) q91 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1)) q109 q134 :);
        have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ qi2 _ q83 q127 q84 :); have q137 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q30 q88 qi2) _ q136 :); have q138 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q30 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q30) q91) q92 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (q65 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q79 (q82.run i)).get
        (q83 i)) q135 q137 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q30 q91 q92) _ q138 :); have q140 := (@Transfer.Prog.models_push q82.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q85) q85) B) q90) q93 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, q37
        (q44.run (q64.run (q69.run (q78.run (q82.run i_1)))))⟩, ((q65 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1))), (q79 (q82.run i_1)).get (q70 (q78.run
        (q82.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i_1 => ((q65 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1), (q79
        (q82.run i_1)).get (q83 i_1))) q132 q139 :); have q141 := (@Transfer.tr_std q82.stage ((ActDataV.script D).K) 0 :); have q142 := (Transfer.tr_eq _ _ (HMatrix.entry B q90 q93) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q140) q141 :); have q173 := (fun (q143 : Reidx q82.stage) (q144 : ∀ (i_1 : ShelfModel.Sample), ¬q37 (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))) ((q65 (q69.run (q78.run
        (q82.run (q143.run i_1))))).get (q70 (q78.run (q82.run (q143.run i_1)))), (q79 (q82.run (q143.run i_1))).get (q70 (q78.run (q82.run (q143.run i_1))))) ((q65 (q69.run (q78.run (q82.run (q143.run i_1))))).get (q83
        (q143.run i_1)), (q79 (q82.run (q143.run i_1))).get (q83 (q143.run i_1))) = 0) => have q145 := (@Transfer.tr_std q143.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q146 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q143.stage) q145 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q143.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ _ _ _ _ q97 q143))) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy
        (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q143.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q147) :);
        have q149 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q143.stage) q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2
        (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i))) q150 (@Transfer.Prog.rep_readType _ _ _ _ _ q147) :); have q152 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.1.2 × ρ.2) _ _ q151 :); have q153 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run
        (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i)) :) q146 q152 :);
        have q154 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q48 _ (fun i => q46 (q64.run (q69.run (q78.run (q82.run (q143.run i)))))) (@Transfer.Prog.models_empty q143.stage) (@Rep.reidx _ q6 _ _ _ (Rep.reidx q81 q82) q143) :);
        have q155 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q153 :); have q156 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run
        (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run
        (q143.run i_1)))))))) * ParamV.jScale u s i)) :) q154 q155 :); have q157 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q67 _ q68 _ (fun i => q65 (q69.run (q78.run (q82.run (q143.run i))))) q156 (Rep.reidx q117 q143) :);
        have q158 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q48 q25 q68) _ q157 :); have q159 := (@Transfer.Prog.models_push q143.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q120 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q48) q25) q86 ((fun i_1 => ⟨⟨PUnit.unit, q46 (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))⟩, ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run
        (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run (q82.run (q143.run i_1))))).get) q156 q158 :);
        have q160 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q48 _ qi1 _ (fun i => q70 (q78.run (q82.run (q143.run i)))) q159 (@Rep.reidx _ _ _ qi1 _ (Rep.reidx (Rep.reidx q71 q78) q82) q143) :);
        have q161 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q25 q86 qi1) _ q160 :); have q163 := (@Transfer.Prog.models_push q143.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q162 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q22) q87 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run
        (q143.run i_1)))))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run (q82.run (q143.run i_1))))).get (q70 (q78.run (q82.run
        (q143.run i_1))))) q153 q161 :); have q164 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q22 q87) _ q163 :); have q165 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q48 q25 q86 qi2) _
        (@Transfer.Prog.models_push _ _ _ q48 _ qi2 _ _ q159 (@Rep.reidx _ _ _ qi2 q83 q84 q143)) :); have q166 := (@Transfer.Prog.models_push q143.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) q162 (Transfer.Prog.push
        ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q7) q22) q91 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i)⟩, Fin (upDy (Nat.cast (q2 (q36.run (q44.run
        (q64.run (q69.run (q78.run (q82.run (q143.run i_1)))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q36.run (q44.run (q64.run (q69.run (q78.run (q82.run
        (q143.run i_1)))))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q65 (q69.run (q78.run (q82.run (q143.run i_1))))).get (q83 (q143.run i_1))) q153 q165 :);
        have q167 := (Transfer.Prog.rep_read _ _ _ _ _ (@ifst._proof_1 q7 q22 q91) _ q166 :); have q168 := (Transfer.tr_eq _ _ (ifst q87) (ifst q91) _ _ q164 q167 :); have q171 := (fun (q169 : ShelfModel.Sample) => have q170 := (q45
        (q64.run (q69.run (q78.run (q82.run (q143.run q169))))) :); (q0 _ q170 _ _ _ _ _ (q144 q169) :) :); (Transfer.doneBase q143.stage _ (Transfer.finish _ _ q168 q171) :) :); (Transfer.dischargeProof _ _ _ k _
        (Transfer.tr_not _ _ q142) q173 :) :); (Transfer.discharge _ _ _ _ _ q81 q175 :) :); (Transfer.discharge _ _ (HP q48 q30) _ _ q77 q176 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q47 q64) q177 :) :);
        (Transfer.discharge _ _ q67 _ _ q63 q179 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q44.stage (Type 1) Type) q180 :) :); (Transfer.dischargeProof _ _ _ hb _ q43 q182 :) :); (Transfer.discharge _ _
        (LeafOp D s i) _ _ q35 q183 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q185 :)
      exact Transfer.doneClose _ _ q187); rename_i qc2 qc1 _; clear B hb qc2 qc1 h k; intro capture B hb capture capture _ capture _ k)
  exact (hb _ _ k).1

lemma sided_tri {B : LeafOp D s i} (hb : sided B) :
    TriV W (mount D.script (W.both i) B) := by
  intro x y g h
  have k := W.both_ne i h
  (suffices q0 : ∀ (capture : ℕ) {B : Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy
                                    (Nat.cast capture * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
                                    (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))) ↥D.K}, (∀ (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy
     (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i))) × Fin (upDy (Nat.cast capture * (s * ParamV.L u ^ 2)))), B x y ≠ 0 → Raw.Edge x y) → ∀ (capture_1 : Type)
     (capture_2 : Port capture_1 (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast capture * ParamV.jScale u s i)))) (x : capture_1) (capture_3 : Port capture_1 (Fin
     (upDy (Nat.cast capture * (s * ParamV.L u ^ 2))))) (y : capture_1), ¬B (capture_2.get x, capture_3.get x) (capture_2.get y, capture_3.get y) = 0 → (capture_3.get x).val ≤ (capture_3.get y).val from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := D.n
      let q6 := GermKit.U.standard Type
      let q7 := fixed (ParamV.Grid u (ParamV.lvl u i))
      let q9 := ParamV.j u q4 s i
      have q10 := @instNPowHy._proof_1 ℕ Nat.instMonoid.toNPow (u.dim + 1) q9
      let q14 := q9 ^ (u.dim + 1)
      let q17 := HFin q14
      let q19 := HFin q9
      let q22 := HPadV u.dim q9
      let q25 := StationV u q4 s i
      let q28 := ParamV.k u q4 s
      let q31 := ProbeV u q4 s
      have q40 := @IntermediateField.instSubfieldClass ℚ ℂ Rat.instField Complex.instField DivisionRing.toRatAlgebra
      have q41 := @SubringClass.toSubsemiringClass _ _ _ _ (@SubfieldClass.toSubringClass _ _ _ _ q40)
      have q42 := @SubsemiringClass.toAddSubmonoidClass _ _ _ _ q41
      have q43 := @AddSubmonoidClass.toZeroMemClass _ _ _ _ q42
      let q49 := D.S
      let q68 := HP q49 q25
      let q85 := ProdObj q25 q31
      let q86 := hpGet (station W i)
      let q87 := ieval q86 x
      let q88 := hpGet (probe W)
      let q89 := ieval q88 x
      let q90 := ipair q87 q89
      let q91 := ieval q86 y
      let q92 := ieval q88 y
      let q93 := ipair q91 q92
      have q94 := @HMatrix.entry._proof_1 q85 q85 ((ActDataV.script D).K) B q90 q93
      let q127 := Arr q49 q31
      have q182 := fun (q1 : ShelfModel.Stage) => have q5 := (@Transfer.tr_std q1 Type (ParamV.Grid u (ParamV.lvl u i)) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i))
        (@Transfer.Prog.models_empty q1) q5 :); have q180 := (fun (q2 : ShelfModel.Sample → ℕ) (q3 : Rep q1 q4 q2) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ q2 (@Transfer.Prog.models_empty q1) q3 :);
        have q12 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q11 :); have q13 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))
        (@Transfer.Prog.models_empty q1) q12 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q1)
        (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q13) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q15 :); have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q1) q16 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) q18
        (@Transfer.Prog.rep_readType q1 _ _ _ _ q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q20 :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i)) :) q8 q21 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q23 :);
        have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q1) q24 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ q11 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q1) q27 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q29 :); have q32 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 i) * (s * ParamV.L u ^ 2))) :) q26 q30 :); have q33 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q32 :); have q34 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ (WheelIdx D s i) _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 i_1) * (s * ParamV.L u ^ 2))) :) (@Transfer.Prog.models_empty q1) q33 :); have q35 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ (WheelIdx D s i) _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast
        (q2 i_1) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 i_1) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 i_1) * (s * ParamV.L u ^ 2))) :) q34 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Matrix ρ.1.2 ρ.2 ↥D.K) _ _ q35 :); have q178 := (fun (q37 : Reidx q1) (q38 : ((i_1 : ShelfModel.Sample) → Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q37.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run i_1)) * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2
        (q37.run i_1)) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run i_1)) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run i_1)) * (s * ParamV.L u ^ 2)))) ↥D.K :)) (q39 : Rep q37.stage B q38) =>
        have q44 := (Transfer.Prog.tr_readProp _ ((fun ρ => ∀ (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast ρ.1.2 * ParamV.jScale u s i))) × Fin (upDy
        (Nat.cast ρ.1.2 * (s * ParamV.L u ^ 2)))), ρ.2 x y ≠ 0 → Raw.Edge x y : ((ρ : (_ : PUnit.{1}) × ℕ) × Matrix ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ((ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast ρ.2 * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy
        (Nat.cast ρ.2 * ParamV.jScale u s i))) × Fin (upDy (Nat.cast ρ.2 * (s * ParamV.L u ^ 2)))) ↥D.K → Prop :)) :) _ _ (@Transfer.Prog.models_push _ _ _ _ _ B _ q38 (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _
        (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ _ q2 q3 q37)) q39) :); have q177 := (fun (q45 : Reidx q37.stage) (q46 : (∀ (i_1 : ShelfModel.Sample) (x y : (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run
        (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * (s * ParamV.L u ^ 2)))), q38
        (q45.run i_1) x y ≠ 0 → Raw.Edge x y :)) => have q51 := (@Transfer.tr_std q45.stage Type (ParamV.Grid u (ParamV.lvl u i)) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u
        (ParamV.lvl u i)) (@Transfer.Prog.models_empty q45.stage) q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q37.run (q45.run i))) (@Transfer.Prog.models_empty q45.stage) (Rep.reidx
        (Rep.reidx q3 q37) q45) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 => upDy (Nat.cast (q2
        (q37.run (q45.run i_1))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q45.stage) q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _ (fun i_1 => upDy (Nat.cast (q2 (q37.run
        (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q45.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q55) :); have q57 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q56 :);
        have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q45.stage) q57 :);
        have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * ParamV.jScale u s i))) q58 (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :);
        have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run
        (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * ParamV.jScale u s i)) :) q52 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
        have q175 := (fun (q47 : ShelfModel.Sample → Type) (q48 : Rep q45.stage q49 q47) => have q50 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ q47 (@Transfer.Prog.models_empty q45.stage) q48 :);
        have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run i_1))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q37.run (q45.run i_1))) * ParamV.jScale u s i)) :) q50 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q63 :); have q174 := (fun (q65 : Reidx q45.stage) (q66 : ((i_1 : ShelfModel.Sample) → Port (q47
        (q65.run i_1)) (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run i_1)))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run
        (q65.run i_1)))) * ParamV.jScale u s i))) :)) (q67 : Rep q65.stage (station W i) q66) => have q172 := (fun (q69 : Reidx q65.stage) (q70 : (i : ShelfModel.Sample) → q47 (q65.run (q69.run i))) (q71 : Rep q69.stage x q70) =>
        have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q69.run i))) (@Transfer.Prog.models_empty q69.stage) (Rep.reidx (Rep.reidx q48 q65) q69) :); have q73 := (Transfer.Prog.rep_read _ _ _ _ _
        (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q69.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx
        (Rep.reidx q3 q37) q45) q65) q69)) :); have q74 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run i))))) * (s * ParamV.L u ^ 2)) :)
        (@Transfer.Prog.models_empty q69.stage) q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q74 :); have q76 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run
        (q45.run (q65.run (q69.run i))))) * (s * ParamV.L u ^ 2))) :) q72 q75 :); have q77 := (Transfer.Prog.rep_readType _ (fun ρ => Port ρ.1.2 ρ.2) _ _ q76 :); have q171 := (fun (q78 : Reidx q69.stage)
        (q79 : ((i : ShelfModel.Sample) → Port (q47 (q65.run (q69.run (q78.run i)))) (Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run i)))))) * (s * ParamV.L u ^ 2)))) :)) (q80 : Rep q78.stage (probe W) q79) =>
        have q81 := (Rep.reidx (Rep.reidx (Rep.reidx q48 q65) q69) q78 :); have q115 := (Rep.reidx (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B _ (@Rep.reidx _ _ _ B q38 q39 q45) q65) q69) q78 :); have q170 := (fun (q82 : Reidx q78.stage)
        (q83 : (i : ShelfModel.Sample) → q47 (q65.run (q69.run (q78.run (q82.run i))))) (q84 : Rep q82.stage y q83) => have q95 := (@Transfer.tr_std q82.stage Type (ParamV.Grid u (ParamV.lvl u i)) :);
        have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q7 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i)) (@Transfer.Prog.models_empty q82.stage) q95 :); have q97 := (Rep.reidx (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx q3 q37) q45) q65) q69) q78) q82 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4 _ (fun i => q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i)))))))
        (@Transfer.Prog.models_empty q82.stage) q97 :); have q99 := (Transfer.Prog.rep_read _ _ _ _ _ (dyLen._proof_1 q4 (ParamV.jScale u s i)) _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ (fun i_1 =>
        upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) (@Transfer.Prog.models_empty q82.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q14 _
        (fun i_1 => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1) :) (@Transfer.Prog.models_empty q82.stage) (Transfer.Prog.rep_read _ _ _ _ _ q10 _ q100) :);
        have q102 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q17 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) :) (@Transfer.Prog.models_empty q82.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q19 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run (q45.run
        (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) q103 (@Transfer.Prog.rep_readType _ _ _ _ _ q100) :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q104 :);
        have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q22 _ (fun i_1 => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast
        (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) :) q96 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q106 :); have q108 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2
        (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) :) (@Transfer.Prog.models_empty q82.stage) q107 :); have q109 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy
        (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q82.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4
        (s * ParamV.L u ^ 2 :)) _ q98) :); have q110 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run
        (q65.run (q69.run (q78.run (q82.run i))))))) * (s * ParamV.L u ^ 2))) :) q108 q110 :); have q112 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q111 :); have q113 := (Transfer.Prog.models_push _ (fun ρ =>
        Type) q6 _ q85 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run
        (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2))) :)
        (@Transfer.Prog.models_empty q82.stage) q112 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q85 _ (fun i_1 => (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2))) :) q113 q112 :); have q116 := (Transfer.Prog.models_push _ (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85 (ActDataV.script D).K) _ B _ (fun i => q38
        (q45.run (q65.run (q69.run (q78.run (q82.run i)))))) q114 (Rep.reidx q115 q82) :); have q117 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q69.run (q78.run (q82.run i)))))
        (@Transfer.Prog.models_empty q82.stage) (Rep.reidx q81 q82) :); have q118 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q25 _ (fun i_1 => ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i)) :) q117 q107 :); have q119 := (Rep.reidx
        (@Rep.reidx _ q68 _ _ _ (@Rep.reidx _ q68 _ _ q66 q67 q69) q78) q82 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Port ρ.1.2 ρ.2) q68 _ (station W i) _ (fun i => q66 (q69.run (q78.run (q82.run i)))) q118 q119 :);
        have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q25 (station W i)) _ q120 :); have q122 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr q49 q25)
        (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q49) q25) q86 ((fun i_1 => ⟨⟨PUnit.unit, q47 (q65.run (q69.run (q78.run
        (q82.run i_1))))⟩, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q66 (q69.run (q78.run (q82.run i_1)))).get) q118 q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ x _ (fun i => q70 (q78.run (q82.run i))) q122 (Rep.reidx (Rep.reidx q71 q78) q82) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q49 q25 q86 x) _ q123 :); have q125 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q87 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q66 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1)))) q111 q124 :);
        have q126 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q31 (probe W)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q6 _ q31 _ _ q117 q110) (@Rep.reidx _ _ _ _ q79 q80 q82)) :);
        have q128 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i))))))) * (s * ParamV.L u ^ 2))) :) q117 q110 :);
        have q129 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q127 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q49) q31) q88 ((fun i => ⟨⟨PUnit.unit, q47 (q65.run (q69.run (q78.run (q82.run i))))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q79 (q82.run i)).get) q128 q126 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ x _
        (fun i => q70 (q78.run (q82.run i))) q129 (Rep.reidx (Rep.reidx q71 q78) q82) :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q88 x) _ q130 :); have q132 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q87) q89 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (q66 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1)))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q79
        (q82.run i)).get (q70 (q78.run (q82.run i)))) q125 q131 :); have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q31 q87 q89) _ q132 :); have q134 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85
        (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q85) q85) B) q90 ((fun i_1 => ⟨⟨⟨PUnit.unit, (ParamV.Grid u
        (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run
        (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast
        (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, q38 (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1)))))⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K)) :) (fun i_1 => ((q66 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1))), (q79
        (q82.run i_1)).get (q70 (q78.run (q82.run i_1))))) q116 q133 :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ y _ q83 q122 q84 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q49 q25 q86 y) _ q135 :); have q137 := (@Transfer.Prog.models_push q82.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q91 ((fun i_1 => ⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i_1 => (q66 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1)) q111 q136 :);
        have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) q49 _ y _ q83 q129 q84 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q88 y) _ q138 :); have q140 := (@Transfer.Prog.models_push q82.stage
        ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q31 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) q25 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q25) q31) q91) q92 ((fun i_1 => ⟨⟨⟨PUnit.unit, ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (q66 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1)⟩ : (ShelfModel.Sample → (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)) :) (fun i => (q79 (q82.run i)).get
        (q83 i)) q137 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 q25 q31 q91 q92) _ q140 :); have q142 := (@Transfer.Prog.models_push q82.stage ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2
        (ActDataV.script D).K) × ρ.1.1.2) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (fun ρ => ρ.1.1.2) q85 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) (HMatrix q85 q85 (ActDataV.script D).K) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6 (Transfer.Prog.push PUnit.{1} (fun ρ =>
        Type) q6 Transfer.Prog.empty q85) q85) B) q90) q93 ((fun i_1 => ⟨⟨⟨⟨PUnit.unit, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run
        (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, (ParamV.Grid u (ParamV.lvl u i) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i) ^ (u.dim + 1)) × Fin
        (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * ParamV.jScale u s i))) × Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run i_1))))))) * (s * ParamV.L u ^ 2)))⟩, q38
        (q45.run (q65.run (q69.run (q78.run (q82.run i_1)))))⟩, ((q66 (q69.run (q78.run (q82.run i_1)))).get (q70 (q78.run (q82.run i_1))), (q79 (q82.run i_1)).get (q70 (q78.run
        (q82.run i_1))))⟩ : (ShelfModel.Sample → (ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × Matrix ρ.1.2 ρ.2 (ActDataV.script D).K) × ρ.1.1.2)) :) (fun i_1 => ((q66 (q69.run (q78.run (q82.run i_1)))).get (q83 i_1), (q79
        (q82.run i_1)).get (q83 i_1))) q134 q141 :); have q143 := (@Transfer.tr_std q82.stage ((ActDataV.script D).K) 0 :); have q144 := (Transfer.tr_eq _ _ (HMatrix.entry B q90 q93) _ _ _
        (Transfer.Prog.rep_read _ _ _ _ _ q94 _ q142) q143 :); have q168 := (fun (q145 : Reidx q82.stage) (q146 : ∀ (i_1 : ShelfModel.Sample), ¬q38 (q45.run (q65.run (q69.run (q78.run (q82.run (q145.run i_1)))))) ((q66 (q69.run (q78.run
        (q82.run (q145.run i_1))))).get (q70 (q78.run (q82.run (q145.run i_1)))), (q79 (q82.run (q145.run i_1))).get (q70 (q78.run (q82.run (q145.run i_1))))) ((q66 (q69.run (q78.run (q82.run (q145.run i_1))))).get (q83
        (q145.run i_1)), (q79 (q82.run (q145.run i_1))).get (q83 (q145.run i_1))) = 0) => have q147 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q28 _ (fun i => upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run
        (q82.run (q145.run i)))))))) * (s * ParamV.L u ^ 2)) :) (@Transfer.Prog.models_empty q145.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (dyLen._proof_1 q4 (s * ParamV.L u ^ 2 :)) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ _ _ _ _ q97 q145))) :); have q148 := (Transfer.Prog.models_push _ (fun ρ => Type) q6 _ q49 _ (fun i => q47 (q65.run (q69.run (q78.run (q82.run
        (q145.run i)))))) (@Transfer.Prog.models_empty q145.stage) (@Rep.reidx _ q6 _ _ _ (Rep.reidx q81 q82) q145) :); have q149 := (Transfer.Prog.rep_readType _ (fun ρ => Fin ρ.2) _ _ q147 :); have q150 := (Transfer.Prog.models_push _
        (fun ρ => Type) q6 _ q31 _ (fun i => Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run (q145.run i)))))))) * (s * ParamV.L u ^ 2))) :) q148 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ =>
        Port ρ.1.2 ρ.2) (HP q49 q31) _ (probe W) _ (fun i => q79 (q82.run (q145.run i))) q150 (Rep.reidx (@Rep.reidx _ _ _ _ q79 q80 q82) q145) :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@hpGet._proof_1 q49 q31
        (probe W)) _ q151 :); have q153 := (@Transfer.Prog.models_push q145.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) q127 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q6
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q6 Transfer.Prog.empty q49) q31) q88 ((fun i => ⟨⟨PUnit.unit, q47 (q65.run (q69.run (q78.run (q82.run (q145.run i)))))⟩, Fin (upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run
        (q78.run (q82.run (q145.run i)))))))) * (s * ParamV.L u ^ 2)))⟩ : (ShelfModel.Sample → (_ : (_ : PUnit.{1}) × Type) × Type)) :) (fun i => (q79 (q82.run (q145.run i))).get) q150 q152 :); have q154 := (Transfer.Prog.models_push _
        (fun ρ => ρ.1.1.2) q49 _ x _ (fun i => q70 (q78.run (q82.run (q145.run i)))) q153 (@Rep.reidx _ _ _ x _ (Rep.reidx (Rep.reidx q71 q78) q82) q145) :); have q155 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 q49 q31 q88 x) _ q154 :); have q156 := (@Transfer.Prog.models_push q145.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q28) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q89
        ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run (q145.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q79 (q82.run (q145.run i))).get
        (q70 (q78.run (q82.run (q145.run i))))) q147 q155 :); have q157 := (Transfer.Prog.rep_read _ _ _ _ _ (@hval._proof_1 q28 q89) _ q156 :); have q158 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q89) _ (fun i => ((q79
        (q82.run (q145.run i))).get (q70 (q78.run (q82.run (q145.run i))))).val) (@Transfer.Prog.models_empty q145.stage) q157 :); have q159 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 q49 q31 q88 y) _
        (@Transfer.Prog.models_push _ _ _ q49 _ y _ _ q153 (@Rep.reidx _ _ _ y q83 q84 q145)) :); have q160 := (@Transfer.Prog.models_push q145.stage ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (HFin q28)
        (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty q28) q92 ((fun i => ⟨PUnit.unit, upDy (Nat.cast (q2 (q37.run (q45.run (q65.run (q69.run (q78.run (q82.run
        (q145.run i)))))))) * (s * ParamV.L u ^ 2))⟩ : (ShelfModel.Sample → (_ : PUnit.{1}) × ℕ)) :) (fun i => (q79 (q82.run (q145.run i))).get (q83 (q145.run i))) q147 q159 :); have q161 := (Transfer.Prog.rep_read _ _ _ _ _
        (@hval._proof_1 q28 q92) _ q160 :); have q162 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hval q92) _ (fun i => ((q79 (q82.run (q145.run i))).get (q83 (q145.run i))).val) q158 q161 :);
        have q163 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q162 :); have q166 := (fun (q164 : ShelfModel.Sample) => have q165 := (q46 (q65.run (q69.run (q78.run (q82.run (q145.run q164))))) :); (q0 _ q165 _ _ _ _ _
        (q146 q164) :) :); (Transfer.doneBase q145.stage _ (Transfer.finish _ _ q163 q166) :) :); (Transfer.dischargeProof _ _ _ k _ (Transfer.tr_not _ _ q144) q168 :) :); (Transfer.discharge _ _ _ _ _ q81 q170 :) :);
        (Transfer.discharge _ _ (HP q49 q31) _ _ q77 q171 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx q48 q65) q172 :) :); (Transfer.discharge _ _ q68 _ _ q64 q174 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q45.stage
        (Type 1) Type) q175 :) :); (Transfer.dischargeProof _ _ _ hb _ q44 q177 :) :); (Transfer.discharge _ _ (LeafOp D s i) _ _ q36 q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q180 :)
      exact Transfer.doneClose _ _ q182); clear B hb x y h k; intro capture B hb capture capture x capture y k)
  exact (hb _ _ k).2

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets

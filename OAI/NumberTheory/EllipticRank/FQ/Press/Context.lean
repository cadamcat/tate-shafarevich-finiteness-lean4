-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.EllipticRank.FQ.Good

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Press
open FQ Gems OAI.NumberTheory.RankCircuits NSA Growth Flow
set_option synthInstance.maxSize 4096

def sumObj (I J : Obj) : Obj := Transfer.Prog.readType ((_ : (_ : PUnit.{1}) × Type _) × Type _) (fun ρ => (delta% (delta% ρ.1).2) ⊕ (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type _) (fun ρ => Type _) (GermKit.U.standard
  (Type _)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type _) (GermKit.U.standard (Type _)) Transfer.Prog.empty I) J)

theorem small_sum {I J : Obj} {G : Scale} (hi : G.Small I) (hj : G.Small J) :
    G.Small (sumObj I J) := by
  have a := hi.finite
  have b := hj.finite
  constructor
  · (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ {J : Type u_2}, Finite J → Finite (I ⊕ J) from (by
        set_option backward.isDefEq.respectTransparency false in
        have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
          (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q23 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage (Type (u_2 + 1)) (Type u_2) :);
          have q22 := (fun (q8 : ShelfModel.Sample → Type u_2) (q9 : Rep q5.stage J q8) => have q10 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ J _ q8
          (@Transfer.Prog.models_empty _) q9)) :); have q21 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard
          (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard (Type u_2)) _ J _
          (fun i => q8 (q11.run i)) q13 (Rep.reidx q9 q11) :); have q15 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q14 :); have q16 := (Transfer.Prog.models_push _ (fun ρ => Type (max u_2 u_1)) (GermKit.U.standard (Type
          (max u_2 u_1))) _ (sumObj I J) _ (fun i => q2 (q5.run (q11.run i)) ⊕ q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q15 :); have q17 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q16 :); have q19 := (fun
          (q18 : ShelfModel.Sample) => q0 (q6 (q11.run q18)) (q12 q18) :); have q20 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (sumObj I J)) _ q17) q19 :); (Transfer.doneBase q11.stage _ q20 :) :);
          (Transfer.dischargeProof _ _ _ b _ q10 q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q22 :) :); (Transfer.dischargeProof _ _ _ a _ q4 q23 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q24 :)
        exact Transfer.doneClose _ _ q26); clear I J hi hj a b; intro I a J b); infer_instance
  · have : (hcard (sumObj I J) : ℝˢ) = (hcard I : ℝˢ) + hcard J := by
      (suffices q0 : ∀ {I : Type u_1}, Finite I → ∀ {J : Type u_2}, Finite J → Nat.cast (Nat.card (I ⊕ J)) = HAdd.hAdd (α := ℝ) (Nat.cast (Nat.card I)) (Nat.cast (Nat.card J)) from (by
          set_option backward.isDefEq.respectTransparency false in
          have q13 := @hnatCast._proof_1 ℝ Real.instNatCast (hcard (sumObj I J))
          have q20 := @instAddHy._proof_1 ℝ Real.instAdd (hnatCast (hcard I)) (hnatCast (hcard J))
          have q39 := fun (q1 : ShelfModel.Stage) => have q37 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _
            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q36 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q7 := (@Transfer.tr_std q5.stage
            (Type (u_2 + 1)) (Type u_2) :); have q35 := (fun (q8 : ShelfModel.Sample → Type u_2) (q9 : Rep q5.stage J q8) => have q10 := (Transfer.tr_fact (IsHFinite J) _ (@Transfer.Prog.tr_readProp _ _ _ _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ J _ q8 (@Transfer.Prog.models_empty _) q9)) :); have q34 := (fun (q11 : Reidx q5.stage) (q12 : ∀ (i : ShelfModel.Sample), Finite (q8 (q11.run i))) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Type u_1)
            (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q5.run (q11.run i))) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx (Rep.reidx q3 q5) q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Type u_2)
            (GermKit.U.standard (Type u_2)) _ J _ (fun i => q8 (q11.run i)) q14 (Rep.reidx q9 q11) :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type
            (max u_2 u_1)) (GermKit.U.standard (Type (max u_2 u_1))) _ (sumObj I J) _ (fun i => q2 (q5.run (q11.run i)) ⊕ q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) q16 :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
            (hcard._proof_1 (sumObj I J)) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard (sumObj I J)) _ (fun i => Nat.card (q2 (q5.run (q11.run i)) ⊕ q8 (q11.run i)))
            (@Transfer.Prog.models_empty q11.stage) q18 :); have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 I) _ q14 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (hcard I) _ (fun i => Nat.card (q2
            (q5.run (q11.run i)))) (@Transfer.Prog.models_empty q11.stage) q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard I)) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ =>
            ℝ) (fixed ℝ) _ (hnatCast (hcard I)) _ (fun i => Nat.cast (Nat.card (q2 (q5.run (q11.run i))))) (@Transfer.Prog.models_empty q11.stage) q23 :); have q25 := (Transfer.Prog.models_push _ (fun ρ => Type u_2) (GermKit.U.standard
            (Type u_2)) _ J _ (fun i => q8 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q9 q11) :); have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (hcard._proof_1 J) _ q25 :); have q27 := (Transfer.Prog.models_push _
            (fun ρ => ℕ) (fixed ℕ) _ (hcard J) _ (fun i => Nat.card (q8 (q11.run i))) (@Transfer.Prog.models_empty q11.stage) q26 :); have q28 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast (hcard J)) _ q27 :);
            have q29 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (hnatCast (hcard J)) _ (fun i => Nat.cast (Nat.card (q8 (q11.run i)))) q24 q28 :); have q30 := (Transfer.tr_eq _ _ (hnatCast (hcard (sumObj I J))) _ _ _
            (Transfer.Prog.rep_read _ _ _ _ _ q13 _ q19) (Transfer.Prog.rep_read _ _ _ _ _ q20 _ q29) :); have q32 := (fun (q31 : ShelfModel.Sample) => q0 (q6 (q11.run q31)) (q12 q31) :); (Transfer.doneBase q11.stage _
            (Transfer.finish _ _ q30 q32) :) :); (Transfer.dischargeProof _ _ _ b _ q10 q34 :) :); (Transfer.dischargeFixed _ _ _ _ _ q7 q35 :) :); (Transfer.dischargeProof _ _ _ a _ q4 q36 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q37 :)
          exact Transfer.doneClose _ _ q39); clear I J hi hj a b; intro I a J b); simp
    rw [this]
    exact hi.mod.add hj.mod

variable (z : Input)
def toks : Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok (delta% ρ.2).C) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
abbrev Tok : Type := toks z
def slots : Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens (delta% ρ.2).C)) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
abbrev Slot : Type := slots z
def modes : Obj.{0} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))
abbrev Mode : Type := modes z
def cold : Mode z := Transfer.Prog.read ((_ : PUnit.{1}) × Frame) (fun ρ => Option (delta% ρ.2).K.V) (fun ρ => none) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) (modes z) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q9 := fun (q1 : ShelfModel.Stage) => have q7 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q4 :); have q6 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Frame) (fun ρ => Option ρ.2.K.V)
                            (fun ρ => none) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (modes z) (fun i => ⟨PUnit.unit, q2 i⟩) q4 q5 :); (Transfer.doneBase q1 _ q6 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q7 :)
                          exact Transfer.doneClose _ _ q9))
def hot (v : z.loc) : Mode z := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × (delta% ρ.2).K.V) (fun ρ => Option (delta% (delta% ρ.1).2).K.V) (fun ρ => some (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  (delta% ρ.2).K.V) (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) v) (modes z) (by
                                    (set_option backward.isDefEq.respectTransparency false in
                                     have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → (q2 (q4.run i)).K.V)
                                       (q6 : Rep q4.stage v q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                                       have q8 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.K.V) (Input.loc z) _ v _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Option ρ.2.K.V) _ _ q7 :);
                                       have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × ρ.2.K.V) (fun ρ => Option ρ.1.2.K.V) (fun ρ => some ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => ρ.2.K.V)
                                       (Input.loc z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) v) (modes z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :);
                                       (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (Input.loc z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                       (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                                     exact Transfer.doneClose _ _ q15))
def contexts : Obj.{1} := Transfer.Prog.readType ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2))

/-- Symbolic context after transfer. -/
abbrev Stage : Type 1 := contexts z

variable {z}
def Tok.depth (t : Tok z) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok (delta% ρ.2).C) (fun ρ => ℝ) (fun ρ => Nat.cast (Catalog.Tok.depth (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Catalog.Tok (delta% ρ.2).C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t) (fixed ℝ) (by
                                      (set_option backward.isDefEq.respectTransparency false in
                                       have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Tok (q2
                                         (q4.run i)).C) (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                         (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast
                                         (Catalog.Tok.depth ρ.2)) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                         (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                       exact Transfer.doneClose _ _ q14))
def Tok.size (t : Tok z) : ℝˢ := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok (delta% ρ.2).C) (fun ρ => ℝ) (fun ρ => Shape.vol (Catalog.Tok.shape (delta% ρ.2))) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Catalog.Tok (delta% ρ.2).C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t) (fixed ℝ) (by
                                     (set_option backward.isDefEq.respectTransparency false in
                                      have q14 := fun (q1 : ShelfModel.Stage) => have q12 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q10 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Tok (q2
                                        (q4.run i)).C) (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                        (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Shape.vol
                                        (Catalog.Tok.shape ρ.2)) _ (fixed ℝ) _ q8 (@Transfer.tr_std q4.stage Type ℝ) :); (Transfer.doneBase q4.stage _ q9 :) :); (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q10 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q12 :)
                                      exact Transfer.doneClose _ _ q14))
def Tok.Fits (t : Tok z) := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok (delta% ρ.2).C) (fun ρ => Catalog.Tok.Fits (delta% (delta% ρ.1).2).s.M (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ =>
  Catalog.Tok (delta% ρ.2).C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t)
def Tok.Good (t : Tok z) := Transfer.Prog.readProp ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok (delta% ρ.2).C) (fun ρ => Inv.Palette.Good (delta% (delta% ρ.1).2).toPalette (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
  (fun ρ => Catalog.Tok (delta% ρ.2).C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t)
def Tok.slot (t : Tok z) : Slot z := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok (delta% ρ.2).C) (fun ρ => Catalog.Slot (Catalog.tokens (delta% (delta% ρ.1).2).C)) (fun ρ => Catalog.Slot.key (delta% ρ.2))
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok (delta% ρ.2).C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) t) (slots z) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Tok (q2
                                            (q4.run i)).C) (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage)
                                            (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot
                                            (Catalog.tokens ρ.2.C)) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Tok ρ.2.C) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.2.C)) (fun ρ =>
                                            Catalog.Slot.key ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Tok ρ.2.C) (toks z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) t)
                                            (slots z) (fun i => ⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
                                            (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                                          exact Transfer.doneClose _ _ q15))

/-- Eligible at working scale (`size` means volume; `fits` checks tree). -/
structure Tok.Active (t : Tok z) : Prop where
  depth : t.depth ≼ z.A
  size : z.G.Mod t.size
  fits : t.Fits

theorem Tok.Active.good {t : Tok z} (h : t.Active) : t.Good := by
  have l : t.depth ≤ z.J := by (set_option backward.isDefEq.respectTransparency false in
                                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                have q5 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) 3 (Tropic.Op.sub q4 (Tok.depth t) (Input.J z)) 7 rfl rfl
                                have q6 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) 1 (Input.J z) 7 rfl rfl
                                have q7 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) 2 (Tok.depth t) 7 rfl rfl
                                have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Tropic.Op.subRow q4 (Tok.depth t) (Input.J z))
                                have q9 := Tropic.Lin.ofZero _ _ true (Input.J z) _ (Tropic.Lin.rzNeg _ _ _ q8)
                                have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                let q18 := Tropic.Step.two q4
                                have q19 := @Iff.mp _ (¬Tropic.Cmp q4 q18 (Input.J z) (Tropic.Step.one q4)) (Iff.refl (¬Grow 2 (Input.J z) 1)) (@And.left _ _ (@Input.j_size z))
                                have q20 := fun (q15 : Tropic.Good q4 true true (Input.J z)) => have q16 := (Tropic.Step.sign_zero q4 (Input.J z) (@And.left _ _ (@And.right _ _ (@Input.j_size z))) q15 :);
                                  (Tropic.Step.cmp_z _ _ _ _ q19 q16 :)
                                have q26 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) 0 z.A 7 rfl rfl
                                have q27 := @Iff.mp _ (¬Tropic.Cmp q4 q18 (Input.J z) z.A) (Iff.refl (¬Grow 2 (Input.J z) z.A)) (And.right (Input.age_size z))
                                have q29 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))))) 7 rfl rfl
                                have q31 := fun (q1 : ¬Tok.depth t ≤ Input.J z) => have q12 := (fun (q10 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (Tok.depth t) (Input.J z))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _)
                                  (@Tropic.Step.sign_cover q4 _ q10)) :); have q13 := (Tropic.Lin.ofGood _ _ _ (Input.J z) _ _ _ q5 (Classical.byContradiction q12) :); have q22 := (fun (q2 : ¬Tropic.Promo q4 true (Input.J z)
                                  (Tok.depth t)) => have q14 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (@Tropic.Lin.ofNotPromo q4 _ _ _ _ _ q7 q2) (Tropic.Pack.spot (Nat.pow 7 3)) q13 :);
                                  (Tropic.Lin.finish q4 ({ base := 7, env := Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => z.A) fun h => Input.J z) (Tropic.fork q4 2 (fun h => Tok.depth t) fun h => Tropic.Op.sub q4 (Tok.depth t)
                                  (Input.J z)) }) true (Input.J z) true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 7 3)) (Tropic.Pack.spot (Nat.pow 7 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) (Tropic.Pack.spot
                                  (Nat.pow 7 3)))) (Tropic.Lin.plus _ _ _ _ _ q9 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q20 :) :); have q23 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22) :);
                                  have q24 := (Tropic.Step.cmp_link _ q18 _ _ q23 (Tropic.Step.cmp_z _ _ _ _ q19) :); have q25 := (Tropic.Step.cmp_link q4 q18 (Tok.depth t) z.A (depth h) q24 :); have q28 := (Tropic.Mag.plus _ _ _ _
                                  (@Tropic.Mag.weak q4 _ q18 q18 _ _ q7 _ _ q26 (depth h) q24 (@Tropic.Mag.rootMark q4 q18)) _ (@Tropic.Mag.weak q4 _ q18 q18 _ _ q6 _ _ q7 q23 (Tropic.Step.cmp_z _ _ _ _ q19)
                                  (@Tropic.Mag.rootMark q4 q18)) :); have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ q26 _ _ q6 q27 q25 _ q28 q29 :); (Tropic.Mag.finish _ _ q30 :)
                                exact Classical.byContradiction q31)
  (suffices q0 : ∀ (capture : Frame) {t : Catalog.Tok (g := capture.g) capture.C}, Catalog.Tok.Fits capture.s.M t → LE.le (α := ℝ) (Nat.cast (Catalog.Tok.depth t)) (Nat.cast capture.s.J) → Inv.Palette.Good capture.toPalette t from (by
      set_option backward.isDefEq.respectTransparency false in
      have q25 := fun (q12 : ShelfModel.Stage) => have q23 := (fun (q13 : ShelfModel.Sample → Frame) (q14 : Rep q12 z.f q13) => have q21 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Catalog.Tok (q13 (q15.run i)).C)
        (q17 : Rep q15.stage t q16) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q13 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q14 q15) :);
        have q19 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ q16 q18 q17 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) (fun ρ => Nat.cast (Catalog.Tok.depth ρ.2)) _ (fixed ℝ) _ q19
        (@Transfer.tr_std q15.stage Type ℝ) :); (Transfer.doneBase q15.stage _ q20 :) :); (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ z.f _ q13
        (@Transfer.Prog.models_empty q12) q14)) q21 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Frame) q23 :)
      have q46 := fun (q1 : ShelfModel.Stage) => have q44 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q42 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Tok (q2 (q4.run i)).C)
        (q6 : Rep q4.stage t q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _
        (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ q5 q7 q6 :); have q9 := (Transfer.Prog.tr_readProp _ (fun ρ => Catalog.Tok.Fits ρ.1.2.s.M ρ.2) _ _ q8 :); have q41 := (fun (q10 : Reidx q4.stage)
        (q11 : ∀ (i : ShelfModel.Sample), Catalog.Tok.Fits (q2 (q4.run (q10.run i))).s.M (q5 (q10.run i))) => have q26 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q25) _ (@Transfer.Prog.models_push _ _ _ _ _ t _ _
        (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty q10.stage) (@Rep.reidx _ _ _ z.f _ (Rep.reidx q3 q4) q10)) (@Rep.reidx _ _ _ t q5 q6 q10)) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
        ℝ) (fixed ℝ) _ (Tok.depth t) _ (fun i => Nat.cast (Catalog.Tok.depth (q5 (q10.run i)))) (@Transfer.Prog.models_empty q10.stage) q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2
        (q4.run (q10.run i))) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (Input.J._proof_1 z) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
        (fixed ℝ) _ (Input.J z) _ (fun i => Nat.cast (q2 (q4.run (q10.run i))).s.J) q27 q29 :); have q31 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q30 :); have q40 := (fun (q32 : Reidx q10.stage)
        (q33 : ∀ (i : ShelfModel.Sample), LE.le (α := ℝ) (Nat.cast (Catalog.Tok.depth (g := (q2 (q4.run (q10.run (q32.run i)))).g) (q5 (q10.run (q32.run i))))) (Nat.cast (q2 (q4.run (q10.run (q32.run i)))).s.J)) =>
        have q34 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run (q32.run i)))) (@Transfer.Prog.models_empty q32.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q10) q32) :);
        have q35 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Tok ρ.2.C) (toks z) _ t _ (fun i => q5 (q10.run (q32.run i))) q34 (@Rep.reidx _ _ _ t _ (@Rep.reidx _ _ _ t q5 q6 q10) q32) :); have q36 := (Transfer.Prog.tr_readProp _
        (fun ρ => Inv.Palette.Good ρ.1.2.toPalette ρ.2) _ _ q35 :); have q38 := (fun (q37 : ShelfModel.Sample) => q0 _ (q11 (q32.run q37)) (q33 q37) :); (Transfer.doneBase q32.stage _ (Transfer.finish (Good t) _ q36 q38) :) :);
        (Transfer.dischargeProof _ _ _ l _ q31 q40 :) :); (Transfer.dischargeProof _ _ _ (fits h) _ q9 q41 :) :); (Transfer.discharge _ _ (toks z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
        (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q44 :)
      exact Transfer.doneClose _ _ q46); clear t h l; intro capture t s l)
  exact ⟨s, by exact_mod_cast l⟩

def Slot.Awake (s : Slot z) := ∃ t : Tok z, t.Active ∧ s = t.slot

namespace Stage

def idx (c : Stage z) : Obj.{0} := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => (delta% ρ.2).I) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
  (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)
instance (c : Stage z) : HFinite c.idx := by (suffices q0 : ∀ (capture : Frame) (c : Ctx (Catalog.Sym (Catalog.tokens capture.C))), Finite c.I from (by
                                                 set_option backward.isDefEq.respectTransparency false in
                                                 have q19 := fun (q1 : ShelfModel.Stage) => have q17 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q15 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx
                                                   (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                   (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :);
                                                   have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (idx c) _ (fun i => (q5 i).I)
                                                   (@Transfer.Prog.models_empty q4.stage) q9 :); have q11 := (Transfer.Prog.tr_readProp _ (fun ρ => Finite ρ.2) _ _ q10 :); have q13 := (fun (q12 : ShelfModel.Sample) => q0 (q2 (q4.run q12))
                                                   (q5 q12) :); have q14 := (Transfer.finish _ _ (Transfer.tr_fact (IsHFinite (idx c)) _ q11) q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                                   (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q15 :) :);
                                                   (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q17 :)
                                                 exact Transfer.doneClose _ _ q19); clear c; intro capture c); infer_instance

def alphabet (c : Stage z) : Obj.{0} := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => (delta% ρ.2).Ω) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
  (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c)
def atSlot (c : Stage z) (i : c.idx) : Slot z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × (delta% ρ.2).I) (fun ρ => Catalog.Slot (Catalog.tokens
  (delta% (delta% (delta% ρ.1).1).2).C)) (fun ρ => (delta% (delta% ρ.1).2).slot (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => (delta% ρ.2).I) (idx c)
  (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) i) (slots z) (by
                                                     (set_option backward.isDefEq.respectTransparency false in
                                                      have q23 := fun (q1 : ShelfModel.Stage) => have q21 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q19 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx
                                                        (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                                        (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _ q5 q7 q6 :);
                                                        have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q8 :); have q18 := (fun (q10 : Reidx q4.stage) (q11 : (i : ShelfModel.Sample) → (q5 (q10.run i)).I)
                                                        (q12 : Rep q10.stage i q11) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q10.run i)))
                                                        (@Transfer.Prog.models_empty q10.stage) (Rep.reidx (Rep.reidx q3 q4) q10) :); have q14 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                        (contexts z) _ c _ (fun i => q5 (q10.run i)) q13 (@Rep.reidx _ _ _ c q5 q6 q10) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx c) _ i _ q11 q14 q12 :);
                                                        have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) _ _ q13 :); have q17 := (@Transfer.Prog.fits q10.stage
                                                        ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2)
                                                        (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) (idx c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx
                                                        (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) i) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q2
                                                        (q4.run (q10.run i))⟩, q5 (q10.run i)⟩, q11 i⟩) q15 q16 :); (Transfer.doneBase q10.stage _ q17 :) :); (Transfer.discharge _ _ (idx c) _ _ q9 q18 :) :); (Transfer.discharge _ _
                                                        (contexts z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q19 :) :);
                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q21 :)
                                                      exact Transfer.doneClose _ _ q23))

/-- Working-size context of active tokens (no auxiliary slots). -/
structure Sound (c : Stage z) : Prop where
  small : z.G.Small c.idx
  awake : ∀ i, (c.atSlot i).Awake

variable {I : Obj.{0}}
def single (s : Slot z) : Stage z := Transfer.Prog.read ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot (Catalog.tokens (delta% ρ.2).C)) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Ctx.single (Catalog.Sym
  (Catalog.tokens (delta% (delta% ρ.1).2).C)) (delta% ρ.2)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens (delta% ρ.2).C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) s) (contexts z) (by
                                         (set_option backward.isDefEq.respectTransparency false in
                                          have q15 := fun (q1 : ShelfModel.Stage) => have q13 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q11 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Catalog.Slot
                                            (Catalog.tokens (q2 (q4.run i)).C)) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run i))
                                            (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) _ s _ q5 q7 q6 :);
                                            have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q7 :); have q10 := (@Transfer.Prog.fits q4.stage ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot
                                            (Catalog.tokens ρ.2.C)) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx.single (Catalog.Sym (Catalog.tokens ρ.1.2.C)) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                            (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) s) (contexts z) (fun i => ⟨⟨PUnit.unit, q2
                                            (q4.run i)⟩, q5 i⟩) q8 q9 :); (Transfer.doneBase q4.stage _ q10 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1
                                            (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q11 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q13 :)
                                          exact Transfer.doneClose _ _ q15))
def prod (c d : Stage z) : Stage z := Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) × Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (fun ρ => Ctx (Catalog.Sym
  (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (fun ρ => Ctx.prod (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (fun ρ => Ctx
  (Catalog.Sym (Catalog.tokens (delta% (delta% ρ.1).2).C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
  (fixed Frame) Transfer.Prog.empty (delta% z.2)) c) d) (contexts z) (by
                                          (set_option backward.isDefEq.respectTransparency false in
                                           have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx
                                             (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q15 := (fun (q7 : Reidx q4.stage) (q8 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run
                                             (q7.run i))).C))) (q9 : Rep q7.stage d q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q7.run i)))
                                             (@Transfer.Prog.models_empty q7.stage) (Rep.reidx (Rep.reidx q3 q4) q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) _ c _
                                             (fun i => q5 (q7.run i)) q10 (@Rep.reidx _ _ _ c q5 q6 q7) :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) _ d _ q8 q11 q9 :);
                                             have q13 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q10 :); have q14 := (@Transfer.Prog.fits q7.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
                                             (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Ctx.prod ρ.1.2 ρ.2) (Transfer.Prog.push
                                             ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (contexts z) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                             (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) d) (contexts z) (fun i =>
                                             ⟨⟨⟨PUnit.unit, q2 (q4.run (q7.run i))⟩, q5 (q7.run i)⟩, q8 i⟩) q12 q13 :); (Transfer.doneBase q7.stage _ q14 :) :); (Transfer.discharge _ _ (contexts z) _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                             (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q15 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                             (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
                                             (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q19 :)
                                           exact Transfer.doneClose _ _ q21))
def pi [h : HFinite I] (c : I ⟶ᵢ contexts z) : Stage z :=
  @Transfer.Prog.read ((ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))) (fun ρ => Ctx (Catalog.Sym
    (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens
    (delta% (delta% (delta% ρ.1).1).2).C)))) => @Ctx.pi (Catalog.Slot (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C)) (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% (delta% ρ.1).1).1).2).C))
    (delta% (delta% (delta% ρ.1).1).2) (@Fintype.ofFinite (delta% (delta% (delta% ρ.1).1).2) (((fun hpb0 => (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Subtype.property ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ =>
         Finite ρ.2) hpb0.fst))) : ∀ (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) × ((delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C)))), Finite (delta% (delta% (delta% ρ.1).1).2)) ρ)) (delta% ρ.2)) (Transfer.Prog.push { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) } (fun (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite (delta% ρ.2) }) => (delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens (delta% (delta% (delta% ρ.1).1).2).C))) (Arr I (contexts z)) (Transfer.Prog.assumeProof ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun (ρ : (_ : (_ : PUnit.{1}) × Frame) × Type) => Finite (delta% ρ.2)) (HFinite I) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun (ρ : (_ : PUnit.{1}) × Frame) => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Frame) (fixed Frame) Transfer.Prog.empty (delta% z.2)) I) h) c) (contexts z) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q29 := fun (q1 : ShelfModel.Stage) => have q27 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1
         (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) :); have q26 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), Finite (q2 (q5.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q24 := (fun (q7 : ShelfModel.Sample → Frame) (q8 : Rep q5.stage z.f q7) =>
         have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q7 (@Transfer.Prog.models_empty q5.stage) q8 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym
         (Catalog.tokens ρ.2.C))) _ _ q10 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q7 i).C))) q9 q11 :);
         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q22 := (fun (q14 : Reidx q5.stage) (q15 : (i : ShelfModel.Sample) → q2 (q5.run (q14.run i)) → Ctx (Catalog.Sym (Catalog.tokens (q7 (q14.run i)).C)))
         (q16 : Rep q14.stage c q15) => have q18 := (fun (q17 : ShelfModel.Sample) => q6 (q14.run q17) :); have q19 := (@Transfer.Prog.models_assumeProof q14.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _
         (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I) h (fun i => ⟨⟨PUnit.unit, q7 (q14.run i)⟩, q2 (q5.run
         (q14.run i))⟩) q18 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q7 q8 q14)) (@Rep.reidx _ _ _ I _
         (Rep.reidx q3 q5) q14)) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (Arr I (contexts z)) _ c _ q15 q19 q16 :); have q21 := (Transfer.Prog.fits _ (fun ρ => Ctx
         (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Ctx.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C))
         (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ (contexts z) _ q20 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
         (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q7 q8 q14))) :); (Transfer.doneBase q14.stage _ q21 :) :); (Transfer.discharge _ _ (Arr I (contexts z)) _ _ q13 q22 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q5.stage (Type 2) Frame) q24 :) :); (Transfer.dischargeProof _ _ _ h _ q4 q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q27 :)
       exact Transfer.doneClose _ _ q29))

theorem Sound.prod {c d : Stage z} (hc : c.Sound) (hd : d.Sound) :
    (c.prod d).Sound := by
  constructor
  · rw [show (c.prod d).idx = sumObj c.idx d.idx from by (suffices q0 : ∀ (capture : Frame) {c d : Ctx (Catalog.Sym (Catalog.tokens capture.C))}, (Ctx.prod c d).I = (c.I ⊕ d.I) from (by
                                                             set_option backward.isDefEq.respectTransparency false in
                                                             let q7 := contexts z
                                                             have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Frame) (q14 : Rep q12 z.f q13) => have q28 := (fun (q15 : Reidx q12)
                                                               (q16 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q13 (q15.run i)).C))) (q17 : Rep q15.stage c q16) => have q26 := (fun (q18 : Reidx q15.stage)
                                                               (q19 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q13 (q15.run (q18.run i))).C))) (q20 : Rep q18.stage d q19) => have q21 := (Transfer.Prog.models_push _
                                                               (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :);
                                                               have q22 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q16 (q18.run i)) q21 (@Rep.reidx _ q7 _ c q16 q17 q18) :);
                                                               have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx
                                                               (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q21 :); have q25 := (@Transfer.Prog.fits q18.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
                                                               (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Ctx.prod ρ.1.2 ρ.2) (Transfer.Prog.push
                                                               ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame)
                                                               (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) d) q7 (fun i =>
                                                               ⟨⟨⟨PUnit.unit, q13 (q15.run (q18.run i))⟩, q16 (q18.run i)⟩, q19 i⟩) q23 q24 :); (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ q7 _ _
                                                               (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q12 _ _ z.f q13 q14 q15))) q26 :) :);
                                                               (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ z.f _ q13
                                                               (@Transfer.Prog.models_empty q12) q14)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Frame) q30 :)
                                                             have q52 := fun (q1 : ShelfModel.Stage) => have q50 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q48 := (fun (q4 : Reidx q1)
                                                               (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q46 := (fun (q8 : Reidx q4.stage)
                                                               (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage d q9) => have q11 := (Transfer.Prog.models_push _ (fun ρ =>
                                                               Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
                                                               have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ q7 _ d _ q9 (@Transfer.Prog.models_push _ _ _ q7 _ c _ _ q11
                                                               (@Rep.reidx _ q7 _ c q5 q6 q8)) q10) :); have q34 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
                                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.prod c d) (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Ctx.prod (q5
                                                               (q8.run i)) (q9 i)) q11 q33 :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q34 :); have q36 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ (idx c) _ (fun i => (q5 (q8.run i)).I) (@Transfer.Prog.models_empty q8.stage) (@Transfer.Prog.rep_readType _ _ _ _ _
                                                               (@Transfer.Prog.models_push _ _ _ q7 _ c _ _ q11 (@Rep.reidx _ q7 _ c q5 q6 q8))) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                                               (Catalog.tokens ρ.2.C))) q7 _ d _ q9 q11 q10 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                               (GermKit.U.standard Type) _ (idx d) _ (fun i => (q9 i).I) q36 q38 :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ⊕ ρ.2) _ _ q39 :);
                                                               have q41 := (Transfer.tr_eq _ _ (idx (Stage.prod c d)) (sumObj (idx c) (idx d)) _ _ q35 q40 :); have q44 := (fun (q42 : ShelfModel.Sample) => @q0 (q2 (q4.run (q8.run q42))) (q5
                                                               (q8.run q42)) (q9 q42) :); (Transfer.doneBase q8.stage _ (Transfer.finish _ _ q41 q44) :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _
                                                               (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q46 :) :); (Transfer.discharge _ _ q7 _ _
                                                               (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q48 :) :);
                                                               (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q50 :)
                                                             exact Transfer.doneClose _ _ q52); clear c d hc hd; intro capture c d); rfl]
    exact small_sum hc.small hd.small
  · intro i
    have : (∃ j, (c.prod d).atSlot i = c.atSlot j) ∨
        (∃ j, (c.prod d).atSlot i = d.atSlot j) := by
      (suffices q0 : ∀ (capture : Frame) {c d : Ctx (Catalog.Sym (Catalog.tokens capture.C))} (i : (Ctx.prod c d).I), (∃ j, (Ctx.prod c d).slot i = c.slot j) ∨ ∃ j, (Ctx.prod c d).slot i = d.slot j from (by
          set_option backward.isDefEq.respectTransparency false in
          let q7 := contexts z
          have q32 := fun (q12 : ShelfModel.Stage) => have q30 := (fun (q13 : ShelfModel.Sample → Frame) (q14 : Rep q12 z.f q13) => have q28 := (fun (q15 : Reidx q12) (q16 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q13
            (q15.run i)).C))) (q17 : Rep q15.stage c q16) => have q26 := (fun (q18 : Reidx q15.stage) (q19 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q13 (q15.run (q18.run i))).C))) (q20 : Rep q18.stage d q19) =>
            have q21 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q13 (q15.run (q18.run i))) (@Transfer.Prog.models_empty q18.stage) (Rep.reidx (Rep.reidx q14 q15) q18) :);
            have q22 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q16 (q18.run i)) q21 (@Rep.reidx _ q7 _ c q16 q17 q18) :); have q23 := (Transfer.Prog.models_push _ (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ q19 q22 q20 :); have q24 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q21 :); have q25 := (@Transfer.Prog.fits q18.stage
            ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) (fun ρ => Ctx.prod ρ.1.2 ρ.2)
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) d) q7 (fun i => ⟨⟨⟨PUnit.unit, q13 (q15.run (q18.run i))⟩, q16 (q18.run i)⟩, q19 i⟩) q23 q24 :);
            (Transfer.doneBase q18.stage _ q25 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q12 _ _ z.f q13 q14 q15))) q26 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q12 _ _ _ _ (@Transfer.Prog.models_push q12 (PUnit.{1}) _ _ _ z.f _ q13
            (@Transfer.Prog.models_empty q12) q14)) q28 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12 (Type 2) Frame) q30 :)
          let q34 := Stage.prod c d
          let q40 := idx q34
          have q70 := fun (q48 : ShelfModel.Stage) => have q68 := (fun (q49 : ShelfModel.Sample → Frame) (q50 : Rep q48 z.f q49) => have q66 := (fun (q51 : Reidx q48) (q52 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q49
            (q51.run i)).C))) (q53 : Rep q51.stage q34 q52) => have q54 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q49 (q51.run i)) (@Transfer.Prog.models_empty q51.stage) (Rep.reidx q50 q51) :);
            have q55 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ q34 _ q52 q54 q53 :); have q56 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q55 :); have q65 := (fun
            (q57 : Reidx q51.stage) (q58 : (i : ShelfModel.Sample) → (q52 (q57.run i)).I) (q59 : Rep q57.stage i q58) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q49 (q51.run (q57.run i)))
            (@Transfer.Prog.models_empty q57.stage) (Rep.reidx (Rep.reidx q50 q51) q57) :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ q34 _ (fun i => q52 (q57.run i)) q60
            (@Rep.reidx _ q7 _ q34 q52 q53 q57) :); have q62 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) q40 _ i _ q58 q61 q59 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) _ _ q60 :);
            have q64 := (@Transfer.Prog.fits q57.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2) (Transfer.Prog.push
            ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) q40 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34) i) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q49 (q51.run (q57.run i))⟩, q52 (q57.run i)⟩, q58 i⟩) q62 q63 :);
            (Transfer.doneBase q57.stage _ q64 :) :); (Transfer.discharge _ _ q40 _ _ q56 q65 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q48 _ _ _ _ (@Transfer.Prog.models_push q48 (PUnit.{1}) _ _ _ z.f _ q49
            (@Transfer.Prog.models_empty q48) q50)) q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q48 (Type 2) Frame) q68 :)
          have q160 := fun (q1 : ShelfModel.Stage) => have q158 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q156 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2
            (q4.run i)).C))) (q6 : Rep q4.stage c q5) => have q154 := (fun (q8 : Reidx q4.stage) (q9 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q4.run (q8.run i))).C))) (q10 : Rep q8.stage d q9) =>
            have q11 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run i))) (@Transfer.Prog.models_empty q8.stage) (Rep.reidx (Rep.reidx q3 q4) q8) :);
            have q33 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ (@Transfer.Prog.models_push _ _ _ q7 _ d _ q9 (@Transfer.Prog.models_push _ _ _ q7 _ c _ _ q11 (@Rep.reidx _ q7 _ c q5 q6 q8)) q10) :);
            have q35 := (@Transfer.Prog.models_push q8.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34
            (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run i))⟩) (fun i => Ctx.prod (q5 (q8.run i)) (q9 i)) q11 q33 :); have q36 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q35 :); have q153 := (fun (q37 : Reidx q8.stage)
            (q38 : (i : ShelfModel.Sample) → (Ctx.prod (q5 (q8.run (q37.run i))) (q9 (q37.run i))).I) (q39 : Rep q37.stage i q38) => have q41 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run
            (q8.run (q37.run i)))) (@Transfer.Prog.models_empty q37.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q37) :); have q42 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i =>
            q5 (q8.run (q37.run i))) q41 (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q37) :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q42 :); have q105 := (fun (q44 : Obj.El (idx c)) (q45 : Reidx q37.stage)
            (q46 : (i : ShelfModel.Sample) → (q5 (q8.run (q37.run (q45.run i)))).I) (q47 : Rep q45.stage q44 q46) => have q71 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q37) q45 :); have q72 := (Transfer.Prog.models_push _
            (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run (q37.run (q45.run i))))) (@Transfer.Prog.models_empty q45.stage) q71 :); have q73 := (Rep.reidx (@Rep.reidx _ q7 _ c _
            (@Rep.reidx _ q7 _ c q5 q6 q8) q37) q45 :); have q74 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q37.run (q45.run i)))) q72 q73 :);
            have q75 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ (fun i => q9 (q37.run (q45.run i))) q74 (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d q9 q10 q37) q45) :);
            have q76 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q75 :); have q77 := (@Transfer.Prog.models_push q45.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34 (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q37.run (q45.run i))))⟩) (fun i => Ctx.prod (q5 (q8.run (q37.run (q45.run i)))) (q9 (q37.run
            (q45.run i)))) q72 q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) q40 _ i _ (fun i => q38 (q45.run i)) q77 (@Rep.reidx _ q40 _ i q38 q39 q45) :); have q79 := (Transfer.Prog.rep_read _ _ _ _ _
            (Transfer.doneClose _ _ q70) _ q78 :); have q102 := (fun (q80 : ShelfModel.Stage) => have q100 := (fun (q81 : ShelfModel.Sample → Frame) (q82 : Rep q80 z.f q81) => have q98 := (fun (q83 : Reidx q80)
            (q84 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q81 (q83.run i)).C))) (q85 : Rep q83.stage c q84) => have q86 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q81 (q83.run i))
            (@Transfer.Prog.models_empty q83.stage) (Rep.reidx q82 q83) :); have q87 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ q84 q86 q85 :); have q88 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.2.I) _ _ q87 :); have q97 := (fun (q89 : Reidx q83.stage) (q90 : (i : ShelfModel.Sample) → (q84 (q89.run i)).I) (q91 : Rep q89.stage q44 q90) => have q92 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q81 (q83.run (q89.run i))) (@Transfer.Prog.models_empty q89.stage) (Rep.reidx (Rep.reidx q82 q83) q89) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q84 (q89.run i)) q92 (@Rep.reidx _ q7 _ c q84 q85 q89) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx c) _ q44 _ q90 q93 q91 :);
            have q95 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) _ _ q92 :); have q96 := (@Transfer.Prog.fits q89.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I)
            (idx c) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) c) q44) (slots z) (fun i =>
            ⟨⟨⟨PUnit.unit, q81 (q83.run (q89.run i))⟩, q84 (q89.run i)⟩, q90 i⟩) q94 q95 :); (Transfer.doneBase q89.stage _ q96 :) :); (Transfer.discharge _ _ (idx c) _ _ q88 q97 :) :); (Transfer.discharge _ _ q7 _ _
            (@Transfer.Prog.rep_readType q80 _ _ _ _ (@Transfer.Prog.models_push q80 (PUnit.{1}) _ _ _ z.f _ q81 (@Transfer.Prog.models_empty q80) q82)) q98 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q80
            (Type 2) Frame) q100 :) :); have q103 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q102) _ (@Transfer.Prog.models_push _ _ _ _ _ q44 _ q46 q74 q47) :); (Transfer.tr_eq _ _ (atSlot q34 i)
            (atSlot c q44) _ _ q79 q103 :) :); have q106 := (@Transfer.tr_ex q37.stage (idx c) (fun i => (q5 (q8.run (q37.run i))).I) (fun j => atSlot q34 i = atSlot c j) (fun i j => (Ctx.prod (q5 (q8.run (q37.run i))) (q9
            (q37.run i))).slot (q38 i) = (q5 (q8.run (q37.run i))).slot j) q43 q105 :); have q147 := (fun (q107 : Obj.El (idx d)) (q108 : Reidx q37.stage) (q109 : (i : ShelfModel.Sample) → (q9 (q37.run (q108.run i))).I)
            (q110 : Rep q108.stage q107 q109) => have q111 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q3 q4) q8) q37) q108 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q8.run
            (q37.run (q108.run i))))) (@Transfer.Prog.models_empty q108.stage) q111 :); have q113 := (Rep.reidx (@Rep.reidx _ q7 _ c _ (@Rep.reidx _ q7 _ c q5 q6 q8) q37) q108 :); have q114 := (Transfer.Prog.models_push _ (fun ρ => Ctx
            (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ c _ (fun i => q5 (q8.run (q37.run (q108.run i)))) q112 q113 :); have q115 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) q7 _ d _ (fun i => q9
            (q37.run (q108.run i))) q114 (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d q9 q10 q37) q108) :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q32) _ q115 :);
            have q117 := (@Transfer.Prog.models_push q108.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q34
            (fun i => ⟨PUnit.unit, q2 (q4.run (q8.run (q37.run (q108.run i))))⟩) (fun i => Ctx.prod (q5 (q8.run (q37.run (q108.run i)))) (q9 (q37.run (q108.run i)))) q112 q116 :); have q118 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.2.I) q40 _ i _ (fun i => q38 (q108.run i)) q117 (@Rep.reidx _ q40 _ i q38 q39 q108) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q70) _ q118 :); have q142 := (fun (q120 : ShelfModel.Stage) =>
            have q140 := (fun (q121 : ShelfModel.Sample → Frame) (q122 : Rep q120 z.f q121) => have q138 := (fun (q123 : Reidx q120) (q124 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q121 (q123.run i)).C)))
            (q125 : Rep q123.stage d q124) => have q126 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q121 (q123.run i)) (@Transfer.Prog.models_empty q123.stage) (Rep.reidx q122 q123) :);
            have q127 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ q124 q126 q125 :); have q128 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q127 :); have q137 := (fun
            (q129 : Reidx q123.stage) (q130 : (i : ShelfModel.Sample) → (q124 (q129.run i)).I) (q131 : Rep q129.stage q107 q130) => have q132 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q121 (q123.run
            (q129.run i))) (@Transfer.Prog.models_empty q129.stage) (Rep.reidx (Rep.reidx q122 q123) q129) :); have q133 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ (fun i => q124
            (q129.run i)) q132 (@Rep.reidx _ q7 _ d q124 q125 q129) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx d) _ q107 _ q130 q133 q131 :); have q135 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot
            (Catalog.tokens ρ.2.C)) _ _ q132 :); have q136 := (@Transfer.Prog.fits q129.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C))
            (fun ρ => ρ.1.2.slot ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) (idx d) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) d) q107) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q121 (q123.run (q129.run i))⟩, q124
            (q129.run i)⟩, q130 i⟩) q134 q135 :); (Transfer.doneBase q129.stage _ q136 :) :); (Transfer.discharge _ _ (idx d) _ _ q128 q137 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q120 _ _ _ _
            (@Transfer.Prog.models_push q120 (PUnit.{1}) _ _ _ z.f _ q121 (@Transfer.Prog.models_empty q120) q122)) q138 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q120 (Type 2) Frame) q140 :) :);
            have q143 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ d _ (fun i => q9 (q37.run (q108.run i))) q112 (@Rep.reidx _ q7 _ d _ (@Rep.reidx _ q7 _ d q9 q10 q37) q108) :);
            have q144 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx d) _ q107 _ q109 q143 q110 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q142) _ q144 :); (Transfer.tr_eq _ _ (atSlot q34 i)
            (atSlot d q107) _ _ q119 q145 :) :); have q148 := (@Transfer.tr_ex q37.stage (idx d) (fun i => (q9 (q37.run i)).I) (fun j => atSlot q34 i = atSlot d j) (fun i j => (Ctx.prod (q5 (q8.run (q37.run i))) (q9 (q37.run i))).slot
            (q38 i) = (q9 (q37.run i)).slot j) (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q7 _ d _ _ q41 (@Rep.reidx _ q7 _ d q9 q10 q37))) q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => @q0 (q2
            (q4.run (q8.run (q37.run q149)))) (q5 (q8.run (q37.run q149))) (q9 (q37.run q149)) (q38 q149) :); have q152 := (Transfer.finish _ _ (Transfer.tr_or _ _ _ _ q106 q148) q151 :); (Transfer.doneBase q37.stage _ q152 :) :);
            (Transfer.discharge _ _ q40 _ _ q36 q153 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx q1 _ _ z.f q2 q3 q4))) q154 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q156 :) :);
            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q158 :)
          exact Transfer.doneClose _ _ q160); clear c d hc hd i; intro capture c d i)
      cases i
      · exact .inl ⟨_,rfl⟩
      · exact .inr ⟨_,rfl⟩
    rcases this with ⟨j,e⟩ | ⟨j,e⟩
    · rw [e]; exact hc.awake _
    · rw [e]; exact hd.awake _

theorem sound_single {s : Slot z} (h : s.Awake) : (single s).Sound := by
  constructor
  · rw [show (single s).idx = fixed Unit from by (suffices q0 : ∀ (capture : Frame) {s : Catalog.Slot (Catalog.tokens capture.C)}, (Ctx.single (Catalog.Sym (Catalog.tokens capture.C)) s).I = Unit from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q8 z.f q9) => have q18 := (fun (q11 : Reidx q8)
                                                       (q12 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q9 (q11.run i)).C)) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                       (fixed Frame) _ z.f _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot
                                                       (Catalog.tokens ρ.2.C)) (slots z) _ s _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q14 :);
                                                       have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot (Catalog.tokens ρ.2.C)) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ =>
                                                       Ctx.single (Catalog.Sym (Catalog.tokens ρ.1.2.C)) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) s) (contexts z) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :);
                                                       (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ z.f _ q9
                                                       (@Transfer.Prog.models_empty q8) q10)) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Frame) q20 :)
                                                     have q34 := fun (q1 : ShelfModel.Stage) => have q32 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q30 := (fun (q4 : Reidx q1)
                                                       (q5 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q2 (q4.run i)).C)) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                       (fixed Frame) _ z.f _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _
                                                       (@Transfer.Prog.models_push _ _ _ _ _ s _ q5 q7 q6) :); have q24 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                       (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (single s) (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Ctx.single (Catalog.Sym
                                                       (Catalog.tokens (q2 (q4.run i)).C)) (q5 i)) q7 q23 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q24 :); have q26 := (Transfer.tr_eq _ _ (idx (single s)) _ _ _ q25
                                                       (@Transfer.tr_std q4.stage Type Unit) :); have q28 := (fun (q27 : ShelfModel.Sample) => @q0 (q2 (q4.run q27)) (q5 q27) :); (Transfer.doneBase q4.stage _
                                                       (Transfer.finish _ _ q26 q28) :) :); (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2
                                                       (@Transfer.Prog.models_empty q1) q3)) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q32 :)
                                                     exact Transfer.doneClose _ _ q34); clear s h; intro capture s); rfl]
    infer_instance
  · intro i
    rwa [show (single s).atSlot i = s from by (suffices q0 : ∀ (capture : Frame) {s : Catalog.Slot (Catalog.tokens capture.C)} (i : (Ctx.single (Catalog.Sym (Catalog.tokens capture.C)) s).I), (Ctx.single (Catalog.Sym
                                                 (Catalog.tokens capture.C)) s).slot i = s from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  have q22 := fun (q8 : ShelfModel.Stage) => have q20 := (fun (q9 : ShelfModel.Sample → Frame) (q10 : Rep q8 z.f q9) => have q18 := (fun (q11 : Reidx q8)
                                                    (q12 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q9 (q11.run i)).C)) (q13 : Rep q11.stage s q12) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                    (fixed Frame) _ z.f _ (fun i => q9 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q10 q11) :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Catalog.Slot
                                                    (Catalog.tokens ρ.2.C)) (slots z) _ s _ q12 q14 q13 :); have q16 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q14 :);
                                                    have q17 := (@Transfer.Prog.fits q11.stage ((ρ : (_ : PUnit.{1}) × Frame) × Catalog.Slot (Catalog.tokens ρ.2.C)) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.2.C))) (fun ρ => Ctx.single
                                                    (Catalog.Sym (Catalog.tokens ρ.1.2.C)) ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) (slots z) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                                    Frame) (fixed Frame) Transfer.Prog.empty z.f) s) (contexts z) (fun i => ⟨⟨PUnit.unit, q9 (q11.run i)⟩, q12 i⟩) q15 q16 :); (Transfer.doneBase q11.stage _ q17 :) :); (Transfer.discharge _ _
                                                    (slots z) _ _ (@Transfer.Prog.rep_readType q8 _ _ _ _ (@Transfer.Prog.models_push q8 (PUnit.{1}) _ _ _ z.f _ q9 (@Transfer.Prog.models_empty q8) q10)) q18 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q8 (Type 2) Frame) q20 :)
                                                  let q24 := single s
                                                  have q52 := fun (q30 : ShelfModel.Stage) => have q50 := (fun (q31 : ShelfModel.Sample → Frame) (q32 : Rep q30 z.f q31) => have q48 := (fun (q33 : Reidx q30)
                                                    (q34 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q31 (q33.run i)).C))) (q35 : Rep q33.stage q24 q34) => have q36 := (Transfer.Prog.models_push _ (fun ρ => Frame)
                                                    (fixed Frame) _ z.f _ (fun i => q31 (q33.run i)) (@Transfer.Prog.models_empty q33.stage) (Rep.reidx q32 q33) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
                                                    (Catalog.tokens ρ.2.C))) (contexts z) _ q24 _ q34 q36 q35 :); have q38 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q37 :); have q47 := (fun (q39 : Reidx q33.stage)
                                                    (q40 : (i : ShelfModel.Sample) → (q34 (q39.run i)).I) (q41 : Rep q39.stage i q40) => have q42 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q31 (q33.run
                                                    (q39.run i))) (@Transfer.Prog.models_empty q39.stage) (Rep.reidx (Rep.reidx q32 q33) q39) :); have q43 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                    (contexts z) _ q24 _ (fun i => q34 (q39.run i)) q42 (@Rep.reidx _ _ _ q24 q34 q35 q39) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx q24) _ i _ q40 q43 q41 :);
                                                    have q45 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) _ _ q42 :); have q46 := (@Transfer.Prog.fits q39.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx
                                                    (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx
                                                    (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) (idx q24) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q24) i) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q31 (q33.run (q39.run i))⟩, q34
                                                    (q39.run i)⟩, q40 i⟩) q44 q45 :); (Transfer.doneBase q39.stage _ q46 :) :); (Transfer.discharge _ _ (idx q24) _ _ q38 q47 :) :); (Transfer.discharge _ _ (contexts z) _ _
                                                    (@Transfer.Prog.rep_readType q30 _ _ _ _ (@Transfer.Prog.models_push q30 (PUnit.{1}) _ _ _ z.f _ q31 (@Transfer.Prog.models_empty q30) q32)) q48 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q30 (Type 2) Frame) q50 :)
                                                  have q68 := fun (q1 : ShelfModel.Stage) => have q66 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q64 := (fun (q4 : Reidx q1)
                                                    (q5 : (i : ShelfModel.Sample) → Catalog.Slot (Catalog.tokens (q2 (q4.run i)).C)) (q6 : Rep q4.stage s q5) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _
                                                    (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _
                                                    (@Transfer.Prog.models_push _ _ _ _ _ s _ q5 q7 q6) :); have q25 := (@Transfer.Prog.models_push q4.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))
                                                    (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q24 (fun i => ⟨PUnit.unit, q2 (q4.run i)⟩) (fun i => Ctx.single (Catalog.Sym
                                                    (Catalog.tokens (q2 (q4.run i)).C)) (q5 i)) q7 q23 :); have q26 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q25 :); have q63 := (fun (q27 : Reidx q4.stage)
                                                    (q28 : (i : ShelfModel.Sample) → (Ctx.single (Catalog.Sym (Catalog.tokens (q2 (q4.run (q27.run i))).C)) (q5 (q27.run i))).I) (q29 : Rep q27.stage i q28) =>
                                                    have q53 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q4.run (q27.run i))) (@Transfer.Prog.models_empty q27.stage) (Rep.reidx
                                                    (Rep.reidx q3 q4) q27) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q22) _ (@Transfer.Prog.models_push _ _ _ _ _ s _ _ q53 (@Rep.reidx _ _ _ s q5 q6 q27)) :);
                                                    have q55 := (@Transfer.Prog.models_push q27.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                    (fixed Frame) Transfer.Prog.empty z.f) q24 (fun i => ⟨PUnit.unit, q2 (q4.run (q27.run i))⟩) (fun i => Ctx.single (Catalog.Sym (Catalog.tokens (q2 (q4.run (q27.run i))).C)) (q5
                                                    (q27.run i))) q53 q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx q24) _ i _ q28 q55 q29 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _
                                                    (Transfer.doneClose _ _ q52) _ q56 :); have q58 := (Transfer.tr_eq _ _ (atSlot q24 i) _ _ _ q57 (@Rep.reidx _ _ _ s q5 q6 q27) :); have q61 := (fun (q59 : ShelfModel.Sample) => @q0 (q2
                                                    (q4.run (q27.run q59))) (q5 (q27.run q59)) (q28 q59) :); (Transfer.doneBase q27.stage _ (Transfer.finish _ _ q58 q61) :) :); (Transfer.discharge _ _ (idx q24) _ _ q26 q63 :) :);
                                                    (Transfer.discharge _ _ (slots z) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ z.f _ q2 (@Transfer.Prog.models_empty q1) q3)) q64 :) :);
                                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q66 :)
                                                  exact Transfer.doneClose _ _ q68); clear s h i; intro capture s i); rfl]

theorem Sound.pi [HFinite I] [z.G.Small I] {c : I ⟶ᵢ contexts z} (h : ∀ i, Sound (c i)) :
    (pi c).Sound := by
  let B : I ⟶ᵢ fixed (Type) := Transfer.Prog.read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × ((delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C)))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → Type) (fun ρ i =>
    ((delta% ρ.2) i).I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => (delta% (delta% ρ.1).2) → Ctx (Catalog.Sym (Catalog.tokens (delta% ρ.2).C))) (Arr I (contexts z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Frame) (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (delta% z.2)) c) (Arr I (fixed Type)) (by
                                   (set_option backward.isDefEq.respectTransparency false in
                                    have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
                                      (@Transfer.Prog.models_empty q1) q3 :); have q22 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
                                      (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q7 :); have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1)
                                      (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q8 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :);
                                      have q20 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Ctx (Catalog.Sym (Catalog.tokens (q4 (q11.run i)).C))) (q13 : Rep q11.stage c q12) =>
                                      have q14 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q11.run i)) (@Transfer.Prog.models_empty q11.stage) (Rep.reidx q3 q11) :);
                                      have q15 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run i)) q14 (Rep.reidx q5 q11) :); have q16 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx
                                      (Catalog.Sym (Catalog.tokens ρ.2.C))) (Arr I (contexts z)) _ c _ q12 q15 q13 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _ (fun i =>
                                      Type) q14 (@Transfer.tr_std q11.stage (Type 1) Type) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q19 := (@Transfer.Prog.fits q11.stage
                                      ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Type) (fun ρ i => (ρ.2 i).I) (Transfer.Prog.push
                                      ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (Arr I (contexts z)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) (fixed Frame)
                                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) c) (Arr I (fixed Type)) (fun i => ⟨⟨⟨PUnit.unit, q2 (q11.run i)⟩, q4 (q11.run i)⟩, q12 i⟩) q16 q18 :);
                                      (Transfer.doneBase q11.stage _ q19 :) :); (Transfer.discharge _ _ (Arr I (contexts z)) _ _ q10 q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q22 :) :);
                                      (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
                                    exact Transfer.doneClose _ _ q26))
  have : ∀ i, z.G.Small (B i) := fun i => by
    rw [show B i = idx (c i) from by (suffices q0 : ∀ {I : Type} (capture : Frame) {c : I → Ctx (Catalog.Sym (Catalog.tokens capture.C))} (i : I), (fun i => (c i).I) i = (c i).I from (by
                                         set_option backward.isDefEq.respectTransparency false in
                                         let q14 := Arr I (contexts z)
                                         have q42 := fun (q18 : ShelfModel.Stage) => have q40 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ I _ q19 (@Transfer.Prog.models_empty q18) q20 :); have q38 := (fun (q21 : ShelfModel.Sample → Frame) (q22 : Rep q18 z.f q21) => have q24 := (Transfer.Prog.models_push _
                                           (fun ρ => Frame) (fixed Frame) _ z.f _ q21 (@Transfer.Prog.models_empty q18) q22 :); have q25 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q24 :);
                                           have q26 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q21 i).C))) q23 q25 :);
                                           have q27 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q26 :); have q37 := (fun (q28 : Reidx q18) (q29 : (i : ShelfModel.Sample) → q19 (q28.run i) → Ctx (Catalog.Sym (Catalog.tokens
                                           (q21 (q28.run i)).C))) (q30 : Rep q28.stage c q29) => have q31 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q28.run i))
                                           (@Transfer.Prog.models_empty q28.stage) (Rep.reidx q20 q28) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q21 (q28.run i)) q31
                                           (Rep.reidx q22 q28) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 _ c _ q29 q32 q30 :); have q34 := (Transfer.Prog.models_push _
                                           (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _ (fun i => Type) q31 (@Transfer.tr_std q28.stage (Type 1) Type) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                           ρ.1.2 → ρ.2) _ _ q34 :); have q36 := (@Transfer.Prog.fits q28.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Type)
                                           (fun ρ i => (ρ.2 i).I) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                           (fun ρ => Frame) (fixed Frame) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) c) (Arr I (fixed Type)) (fun i => ⟨⟨⟨PUnit.unit, q19
                                           (q28.run i)⟩, q21 (q28.run i)⟩, q29 i⟩) q33 q35 :); (Transfer.doneBase q28.stage _ q36 :) :); (Transfer.discharge _ _ q14 _ _ q27 q37 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18
                                           (Type 2) Frame) q38 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q40 :)
                                         have q70 := fun (q1 : ShelfModel.Stage) => have q68 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                           (GermKit.U.standard Type) _ I _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q66 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q7 := (Transfer.Prog.models_push _
                                           (fun ρ => Frame) (fixed Frame) _ z.f _ q4 (@Transfer.Prog.models_empty q1) q5 :); have q8 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q7 :);
                                           have q9 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q8 :);
                                           have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q9 :); have q65 := (fun (q11 : Reidx q1) (q12 : (i : ShelfModel.Sample) → q2 (q11.run i) → Ctx (Catalog.Sym (Catalog.tokens (q4
                                           (q11.run i)).C))) (q13 : Rep q11.stage c q12) => have q63 := (fun (q15 : Reidx q11.stage) (q16 : (i : ShelfModel.Sample) → q2 (q11.run (q15.run i))) (q17 : Rep q15.stage i q16) =>
                                           have q43 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                           (Rep.reidx q3 q11) q15) :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run (q15.run i))) q43 (Rep.reidx (Rep.reidx q5 q11) q15) :);
                                           have q45 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q14 _ c _ (fun i => q12 (q15.run i)) q44 (Rep.reidx q13 q15) :);
                                           have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q42) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _
                                           (fun i => Type) q43 (@Transfer.tr_std q15.stage (Type 1) Type) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr I (fixed Type)) _ B _ (fun i i_1 => (q12
                                           (q15.run i) i_1).I) q47 q46 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q48 q17 :); have q50 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                           (fixed Type) B i) _ q49 :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q11.run (q15.run i))) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx
                                           (Rep.reidx q5 q11) q15) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (contexts z) _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q11.run
                                           (q15.run i))).C))) q43 (@Transfer.Prog.rep_readType _ _ _ _ _ q51) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q14 _ c _ (fun i => q12 (q15.run i)) q52
                                           (Rep.reidx q13 q15) :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ i _ q16 q53 q17 :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I
                                           (contexts z) c i) _ q54 :); have q56 := (@Transfer.Prog.models_push q15.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (contexts z)
                                           (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (ieval c i) (fun i => ⟨PUnit.unit, q4 (q11.run (q15.run i))⟩) (fun i => q12 (q15.run i) (q16 i)) q51 q55 :);
                                           have q57 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q56 :); have q58 := (Transfer.tr_eq _ _ (ieval B i) (idx (ieval c i)) _ _ q50 q57 :); have q61 := (fun (q59 : ShelfModel.Sample) =>
                                           @q0 (q2 (q11.run (q15.run q59))) (q4 (q11.run (q15.run q59))) (q12 (q15.run q59)) (q16 q59) :); (Transfer.doneBase q15.stage _ (Transfer.finish _ _ q58 q61) :) :); (Transfer.discharge _ _ _ _ _
                                           (Rep.reidx q3 q11) q63 :) :); (Transfer.discharge _ _ q14 _ _ q10 q65 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q66 :) :);
                                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q68 :)
                                         exact Transfer.doneClose _ _ q70); rename_i qc1 qc0; clear I pi qc1 qc0 c h B i; intro I capture c i); rfl]
    exact (h i).small
  constructor
  · rw [show (Stage.pi c).idx = ISigma B from by (suffices q0 : ∀ (capture : Frame), ∀ {x10 : Type}, ∀ [x11 : Finite x10], ∀ {x12 : x10 → Ctx (Catalog.Sym (Catalog.tokens capture.C))}, @Eq Type (@SlotList.I (Catalog.Slot
                                                    (Catalog.tokens capture.C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens capture.C))
                                                    (Catalog.Sym (Catalog.tokens capture.C)) x10 (@Fintype.ofFinite x10 (pi._proof_1 ⟨⟨⟨⟨PUnit.unit, capture⟩, x10⟩, x11⟩, x12⟩)) x12))) ((i : x10) × (x12 i).I) from (by
                                                     set_option backward.isDefEq.respectTransparency false in
                                                     rename_i qi1 _
                                                     let q10 := contexts z
                                                     let q16 := Arr I q10
                                                     let q36 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I
                                                     have q46 := fun (q18 : ShelfModel.Stage) => have q44 := (fun (q19 : ShelfModel.Sample → Type) (q20 : Rep q18 I q19) => have q21 := (Transfer.tr_fact (IsHFinite I) _
                                                       (@Transfer.Prog.tr_readProp q18 _ _ _ _ (@Transfer.Prog.models_push q18 (PUnit.{1}) _ _ _ I _ q19 (@Transfer.Prog.models_empty q18) q20)) :); have q43 := (fun (q22 : Reidx q18)
                                                       (q23 : ∀ (i : ShelfModel.Sample), Finite (q19 (q22.run i))) => have q26 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q19 (q22.run i))
                                                       (@Transfer.Prog.models_empty q22.stage) (Rep.reidx q20 q22) :); have q41 := (fun (q24 : ShelfModel.Sample → Frame) (q25 : Rep q22.stage z.f q24) =>
                                                       have q27 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q24 (@Transfer.Prog.models_empty q22.stage) q25 :); have q28 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                                       Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q27 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Ctx (Catalog.Sym
                                                       (Catalog.tokens (q24 i).C))) q26 q28 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q29 :); have q40 := (fun (q31 : Reidx q22.stage)
                                                       (q32 : (i : ShelfModel.Sample) → q19 (q22.run (q31.run i)) → Ctx (Catalog.Sym (Catalog.tokens (q24 (q31.run i)).C))) (q33 : Rep q31.stage c q32) => have q35 := (fun
                                                       (q34 : ShelfModel.Sample) => q23 (q31.run q34) :); have q37 := (@Transfer.Prog.models_assumeProof q31.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q36 qi1
                                                       (fun i => ⟨⟨PUnit.unit, q24 (q31.run i)⟩, q19 (q22.run (q31.run i))⟩) q35 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                       (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q24 q25 q31)) (@Rep.reidx _ _ _ I _ (Rep.reidx q20 q22) q31)) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx
                                                       (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q16 _ c _ q32 q37 q33 :); have q39 := (Transfer.Prog.fits _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun
                                                       (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Ctx.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C))
                                                       (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ q10 _ q38 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _
                                                       (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q24 q25 q31))) :); (Transfer.doneBase q31.stage _ q39 :) :);
                                                       (Transfer.discharge _ _ q16 _ _ q30 q40 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q22.stage (Type 2) Frame) q41 :) :);
                                                       (Transfer.dischargeProof _ _ _ qi1 _ q21 q43 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q18 (Type 1) Type) q44 :)
                                                     have q79 := fun (q55 : ShelfModel.Stage) => have q77 := (fun (q56 : ShelfModel.Sample → Type) (q57 : Rep q55 I q56) => have q60 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                       (GermKit.U.standard Type) _ I _ q56 (@Transfer.Prog.models_empty q55) q57 :); have q75 := (fun (q58 : ShelfModel.Sample → Frame) (q59 : Rep q55 z.f q58) =>
                                                       have q61 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q58 (@Transfer.Prog.models_empty q55) q59 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx
                                                       (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _ (fun i => Ctx (Catalog.Sym
                                                       (Catalog.tokens (q58 i).C))) q60 q62 :); have q64 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q63 :); have q74 := (fun (q65 : Reidx q55)
                                                       (q66 : (i : ShelfModel.Sample) → q56 (q65.run i) → Ctx (Catalog.Sym (Catalog.tokens (q58 (q65.run i)).C))) (q67 : Rep q65.stage c q66) => have q68 := (Transfer.Prog.models_push _
                                                       (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q56 (q65.run i)) (@Transfer.Prog.models_empty q65.stage) (Rep.reidx q57 q65) :); have q69 := (Transfer.Prog.models_push _
                                                       (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q58 (q65.run i)) q68 (Rep.reidx q59 q65) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym
                                                       (Catalog.tokens ρ.2.C))) q16 _ c _ q66 q69 q67 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ (fixed Type) _ (fun i => Type) q68
                                                       (@Transfer.tr_std q65.stage (Type 1) Type) :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q71 :); have q73 := (@Transfer.Prog.fits q65.stage
                                                       ((ρ : (_ : (_ : PUnit.{1}) × Type) × Frame) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C)))) (fun ρ => ρ.1.1.2 → Type) (fun ρ i => (ρ.2 i).I) (Transfer.Prog.push
                                                       ((_ : (_ : PUnit.{1}) × Type) × Frame) (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q16 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Frame) (fixed Frame)
                                                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) z.f) c) (Arr I (fixed Type)) (fun i => ⟨⟨⟨PUnit.unit, q56 (q65.run i)⟩, q58
                                                       (q65.run i)⟩, q66 i⟩) q70 q72 :); (Transfer.doneBase q65.stage _ q73 :) :); (Transfer.discharge _ _ q16 _ _ q64 q74 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55
                                                       (Type 2) Frame) q75 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q55 (Type 1) Type) q77 :)
                                                     have q94 := fun (q1 : ShelfModel.Stage) => have q92 := (fun (q2 : ShelfModel.Sample → Frame) (q3 : Rep q1 z.f q2) => have q90 := (fun (q4 : ShelfModel.Sample → Type) (q5 : Rep q1 I q4) =>
                                                       have q6 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q4 (@Transfer.Prog.models_empty q1) q5)) :);
                                                       have q89 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), Finite (q4 (q7.run i))) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _
                                                       (fun i => q4 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q5 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q10 _
                                                       (fun i => Ctx (Catalog.Sym (Catalog.tokens (q2 (q7.run i)).C))) q9 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _
                                                       (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 _ _ z.f q2 q3 q7))) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q88 := (fun
                                                       (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q4 (q7.run (q13.run i)) → Ctx (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C))) (q15 : Rep q13.stage c q14) =>
                                                       have q17 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
                                                       (Rep.reidx q3 q7) q13) :); have q48 := (fun (q47 : ShelfModel.Sample) => q8 (q13.run q47) :); have q49 := (@Transfer.Prog.models_assumeProof q13.stage
                                                       ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q36 qi1 (fun i => ⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q4 (q7.run (q13.run i))⟩) q48
                                                       (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q17 (@Rep.reidx _ _ _ I _ (Rep.reidx q5 q7) q13)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym
                                                       (Catalog.tokens ρ.1.1.2.C))) q16 _ c _ q14 q49 q15 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q46) _ q50 :);
                                                       have q52 := (@Transfer.Prog.models_push q13.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q10 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
                                                       (fixed Frame) Transfer.Prog.empty z.f) (Stage.pi c) (fun i => ⟨PUnit.unit, q2 (q7.run (q13.run i))⟩) (fun (i : ShelfModel.Sample) => @Ctx.pi (Catalog.Slot (Catalog.tokens (q2 (q7.run
                                                       (q13.run i))).C)) (Catalog.Sym (Catalog.tokens (q2 (q7.run (q13.run i))).C)) (q4 (q7.run (q13.run i))) (Fintype.ofFinite (q4 (q7.run (q13.run i)))) (q14 i)) q17 q51 :);
                                                       have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q4 (q7.run
                                                       (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx (Rep.reidx q5 q7) q13) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q79) _
                                                       (@Transfer.Prog.models_push _ _ _ q16 _ c _ q14 (@Transfer.Prog.models_push _ _ _ _ _ z.f _ _ q54 (Rep.reidx (Rep.reidx q3 q7) q13)) q15) :); have q81 := (Transfer.Prog.models_push _
                                                       (fun ρ => ρ.2 → Type) (Arr I (fixed Type)) _ B _ (fun i i_1 => (q14 i i_1).I) q54 q80 :); have q82 := (Transfer.Prog.rep_readType _ (fun ρ => Sigma ρ.2) _ _ q81 :);
                                                       have q83 := (Transfer.tr_eq _ _ (idx (Stage.pi c)) (ISigma B) _ _ q53 q82 :); have q86 := (fun (q84 : ShelfModel.Sample) => @q0 (q2 (q7.run (q13.run q84))) _ (q8 (q13.run q84))
                                                       (q14 q84) :); (Transfer.doneBase q13.stage _ (Transfer.finish _ _ q83 q86) :) :); (Transfer.discharge _ _ q16 _ _ q12 q88 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q6 q89 :) :);
                                                       (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q90 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q92 :)
                                                     exact Transfer.doneClose _ _ q94); rename_i qc1 qc0; clear I pi qc1 qc0 c h B this; intro capture I _ c); rfl]
    infer_instance
  · intro i
    obtain ⟨j,k,e⟩ : ∃ j k, (Stage.pi c).atSlot i = atSlot (c j) k := by
      (suffices q0 : ∀ {x10 : Type}, ∀ (capture : Frame), ∀ {x12 : x10 → Ctx (Catalog.Sym (Catalog.tokens capture.C))}, ∀ [x13 : Finite x10], ∀ (x14 : @SlotList.I (Catalog.Slot (Catalog.tokens capture.C)) (@Ctx.toSlotList (Catalog.Slot
         (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) x10 (@Fintype.ofFinite x10 (pi._proof_1
         ⟨⟨⟨⟨PUnit.unit, capture⟩, x10⟩, x13⟩, x12⟩)) x12))), @Exists x10 (fun (j : x10) => @Exists ((x12 j).I) (fun (k : (x12 j).I) => @Eq (Catalog.Slot (Catalog.tokens capture.C)) (@SlotList.slot (Catalog.Slot (Catalog.tokens capture.C))
         (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens capture.C)) (Catalog.Sym (Catalog.tokens capture.C)) x10 (@Fintype.ofFinite x10 (pi._proof_1
         ⟨⟨⟨⟨PUnit.unit, capture⟩, x10⟩, x13⟩, x12⟩)) x12)) x14) ((x12 j).slot k))) from (by
          set_option backward.isDefEq.respectTransparency false in
          rename_i qi1 _
          let q7 := contexts z
          let q15 := Arr I q7
          let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) I
          have q48 := fun (q20 : ShelfModel.Stage) => have q46 := (fun (q21 : ShelfModel.Sample → Type) (q22 : Rep q20 I q21) => have q23 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp q20 _ _ _ _
            (@Transfer.Prog.models_push q20 (PUnit.{1}) _ _ _ I _ q21 (@Transfer.Prog.models_empty q20) q22)) :); have q45 := (fun (q24 : Reidx q20) (q25 : ∀ (i : ShelfModel.Sample), Finite (q21 (q24.run i))) =>
            have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q21 (q24.run i)) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q22 q24) :); have q43 := (fun
            (q26 : ShelfModel.Sample → Frame) (q27 : Rep q24.stage z.f q26) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q26 (@Transfer.Prog.models_empty q24.stage) q27 :);
            have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym
            (Catalog.tokens (q26 i).C))) q28 q30 :); have q32 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q31 :); have q42 := (fun (q33 : Reidx q24.stage) (q34 : (i : ShelfModel.Sample) → q21 (q24.run (q33.run i)) → Ctx
            (Catalog.Sym (Catalog.tokens (q26 (q33.run i)).C))) (q35 : Rep q33.stage c q34) => have q37 := (fun (q36 : ShelfModel.Sample) => q25 (q33.run q36) :); have q39 := (@Transfer.Prog.models_assumeProof q33.stage
            ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q38 qi1 (fun i => ⟨⟨PUnit.unit, q26 (q33.run i)⟩, q21 (q24.run (q33.run i))⟩) q37 (@Transfer.Prog.models_push _ _ _ _ _ I _ _ (@Transfer.Prog.models_push _
            (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f q26 q27 q33)) (@Rep.reidx _ _ _ I _ (Rep.reidx q22 q24) q33)) :); have q40 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym
            (Catalog.tokens ρ.1.1.2.C))) q15 _ c _ q34 q39 q35 :); have q41 := (Transfer.Prog.fits _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.1.2.C))) (fun
            (ρ : (ρ : { ρ : (_ : (_ : PUnit.{1}) × Frame) × Type // Finite ρ.2 }) × (ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C)))) => @Ctx.pi (Catalog.Slot (Catalog.tokens ρ.1.1.1.2.C)) (Catalog.Sym
            (Catalog.tokens ρ.1.1.1.2.C)) ρ.1.1.2 (@Fintype.ofFinite ρ.1.1.2 ρ.1.2) ρ.2) _ q7 _ q40 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _)
            (@Rep.reidx _ _ _ z.f q26 q27 q33))) :); (Transfer.doneBase q33.stage _ q41 :) :); (Transfer.discharge _ _ q15 _ _ q32 q42 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q24.stage (Type 2) Frame) q43 :) :);
            (Transfer.dischargeProof _ _ _ qi1 _ q23 q45 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 1) Type) q46 :)
          have q101 := fun (q78 : ShelfModel.Stage) => have q99 := (fun (q79 : ShelfModel.Sample → Frame) (q80 : Rep q78 z.f q79) => have q97 := (fun (q81 : Reidx q78) (q82 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q79
            (q81.run i)).C))) (q83 : Rep q81.stage (Stage.pi c) q82) => have q84 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q79 (q81.run i)) (@Transfer.Prog.models_empty q81.stage)
            (Rep.reidx q80 q81) :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (Stage.pi c) _ q82 q84 q83 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q85 :);
            have q95 := (fun (q87 : Reidx q81.stage) (q88 : (i : ShelfModel.Sample) → (q82 (q87.run i)).I) (q89 : Rep q87.stage i q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q79 (q81.run
            (q87.run i))) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q80 q81) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ (Stage.pi c) _ (fun i => q82
            (q87.run i)) q90 (@Rep.reidx _ q7 _ _ q82 q83 q87) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx (Stage.pi c)) _ i _ q88 q91 q89 :); have q93 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot
            (Catalog.tokens ρ.2.C)) _ _ q90 :); have q94 := (@Transfer.Prog.fits q87.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ =>
            ρ.1.2.slot ρ.2) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) (idx (Stage.pi c)) (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.pi c)) i) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q79 (q81.run (q87.run i))⟩, q82
            (q87.run i)⟩, q88 i⟩) q92 q93 :); (Transfer.doneBase q87.stage _ q94 :) :); (Transfer.discharge _ _ (idx (Stage.pi c)) _ _ q86 q95 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q78 _ _ _ _
            (@Transfer.Prog.models_push q78 (PUnit.{1}) _ _ _ z.f _ q79 (@Transfer.Prog.models_empty q78) q80)) q97 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q78 (Type 2) Frame) q99 :)
          have q161 := fun (q1 : ShelfModel.Stage) => have q159 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
            (@Transfer.Prog.models_empty q1) q3 :); have q157 := (fun (q4 : ShelfModel.Sample → Frame) (q5 : Rep q1 z.f q4) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ q4
            (@Transfer.Prog.models_empty q1) q5 :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q8 :); have q10 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard
            (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 i).C))) q6 q9 :); have q11 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q10 :); have q156 := (fun (q12 : Reidx q1)
            (q13 : (i : ShelfModel.Sample) → q2 (q12.run i) → Ctx (Catalog.Sym (Catalog.tokens (q4 (q12.run i)).C))) (q14 : Rep q12.stage c q13) => have q16 := (Transfer.tr_fact (IsHFinite I) _ (@Transfer.Prog.tr_readProp _ _ _ _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ I _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx q1 _ _ I q2 q3 q12))) :); have q155 := (fun (q17 : Reidx q12.stage) (q18 : ∀ (i : ShelfModel.Sample), Finite (q2 (q12.run
            (q17.run i)))) => have q19 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q17.run i))) (@Transfer.Prog.models_empty q17.stage) (Rep.reidx (Rep.reidx q5 q12) q17) :);
            have q49 := (@Transfer.Prog.models_assumeProof q17.stage ((_ : (_ : PUnit.{1}) × Frame) × Type) (fun ρ => Finite ρ.2) _ q38 qi1 (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q17.run i))⟩, q2 (q12.run (q17.run i))⟩) q18
            (@Transfer.Prog.models_push _ _ _ _ _ I _ _ q19 (@Rep.reidx _ _ _ I _ (@Rep.reidx q1 _ _ I q2 q3 q12) q17)) :); have q50 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ c _
            (fun i => q13 (q17.run i)) q49 (@Rep.reidx _ q15 _ c q13 q14 q17) :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q50 :); have q52 := (@Transfer.Prog.models_push q17.stage
            ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.pi c) (fun i => ⟨PUnit.unit, q4 (q12.run
            (q17.run i))⟩) (fun (x35 : ShelfModel.Sample) => @Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run x35))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run x35))).C)) (q2 (q12.run (q17.run x35))) (Fintype.ofFinite
            (q2 (q12.run (q17.run x35)))) (q13 (q17.run x35))) q19 q51 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q52 :); have q153 := (fun (q54 : Reidx q17.stage) (q55 : ∀ (x38 : ShelfModel.Sample), @SlotList.I
            (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x38)))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x38)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run
            (q54.run x38)))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x38)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run x38)))).C)) (q2 (q12.run (q17.run (q54.run x38))))
            (Fintype.ofFinite (q2 (q12.run (q17.run (q54.run x38))))) (q13 (q17.run (q54.run x38)))))) (q56 : Rep q54.stage i q55) =>
            have q147 : (∀ (q57 : Obj.El I), ∀ (q58 : Reidx q54.stage), ∀ (q59 : (i : ShelfModel.Sample) → q2 (q12.run (q17.run (q54.run (q58.run i))))), (Rep q58.stage q57 q59) → @Transfer.Tr q58.stage (∃ x, atSlot (Stage.pi c) i = atSlot
              (ieval c q57) x) (fun (x45 : ShelfModel.Sample) => @Exists ((q13 (q17.run (q54.run (q58.run x45))) (q59 x45)).I) (fun (y : (q13 (q17.run (q54.run (q58.run x45))) (q59 x45)).I) => @Eq (Catalog.Slot (Catalog.tokens (q4 (q12.run
              (q17.run (q54.run (q58.run x45))))).C)) (@SlotList.slot (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x45))))).C)) (@Ctx.toSlotList (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run
              (q58.run x45))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x45))))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x45))))).C)) (Catalog.Sym (Catalog.tokens
              (q4 (q12.run (q17.run (q54.run (q58.run x45))))).C)) (q2 (q12.run (q17.run (q54.run (q58.run x45))))) (Fintype.ofFinite (q2 (q12.run (q17.run (q54.run (q58.run x45)))))) (q13 (q17.run (q54.run (q58.run x45)))))) (q55
              (q58.run x45))) ((q13 (q17.run (q54.run (q58.run x45))) (q59 x45)).slot y)))) := (fun (q57 : Obj.El I) (q58 : Reidx q54.stage) (q59 : (i : ShelfModel.Sample) → q2 (q12.run (q17.run (q54.run (q58.run i)))))
            (q60 : Rep q58.stage q57 q59) => have q61 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q5 q12) q17) q54) q58 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run (q17.run
            (q54.run (q58.run i))))) (@Transfer.Prog.models_empty q58.stage) q61 :); have q63 := (Transfer.Prog.rep_readType _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q62 :); have q64 := (Rep.reidx (Rep.reidx (Rep.reidx
            (Rep.reidx q3 q12) q17) q54) q58 :); have q65 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q17.run (q54.run (q58.run i)))))
            (@Transfer.Prog.models_empty q58.stage) q64 :); have q66 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run
            (q58.run i))))).C))) q65 q63 :); have q67 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q15 _ c _ (fun i => q13 (q17.run (q54.run (q58.run i)))) q66 (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c _
            (@Rep.reidx _ q15 _ c q13 q14 q17) q54) q58) :); have q68 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q57 _ q59 q67 q60 :); have q69 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 c q57) _ q68 :);
            let q70 := (ieval c q57 :); have q71 := (@Transfer.Prog.models_push q58.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame)
            (fixed Frame) Transfer.Prog.empty z.f) q70 (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q54.run (q58.run i))))⟩) (fun i => q13 (q17.run (q54.run (q58.run i))) (q59 i)) q62 q69 :); have q72 := (Transfer.Prog.rep_readType _
            (fun ρ => ρ.2.I) _ _ q71 :); let q74 := (idx q70 :); have q145 := (fun (q73 : Obj.El q74) (q75 : Reidx q58.stage) (q76 : (i : ShelfModel.Sample) → (q13 (q17.run (q54.run (q58.run (q75.run i)))) (q59 (q75.run i))).I)
            (q77 : Rep q75.stage q73 q76) => have q103 := (fun (q102 : ShelfModel.Sample) => q18 (q54.run (q58.run (q75.run q102))) :); have q104 := (@Transfer.Prog.models_assumeProof q75.stage ((_ : (_ : PUnit.{1}) × Frame) × Type)
            (fun ρ => Finite ρ.2) _ q38 qi1 (fun i => ⟨⟨PUnit.unit, q4 (q12.run (q17.run (q54.run (q58.run (q75.run i)))))⟩, q2 (q12.run (q17.run (q54.run (q58.run (q75.run i)))))⟩) q103 (@Transfer.Prog.models_push _ _ _ _ _ I _ _
            (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ z.f _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ _ _ z.f _ q61 q75)) (@Rep.reidx _ _ _ I _ q64 q75)) :); have q105 := (Rep.reidx (@Rep.reidx _ q15 _ c _
            (@Rep.reidx _ q15 _ c _ (@Rep.reidx _ q15 _ c q13 q14 q17) q54) q58) q75 :); have q106 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → Ctx (Catalog.Sym (Catalog.tokens ρ.1.1.2.C))) q15 _ c _ (fun i => q13 (q17.run (q54.run
            (q58.run (q75.run i))))) q104 q105 :); have q107 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q48) _ q106 :); have q108 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q4 (q12.run
            (q17.run (q54.run (q58.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ z.f _ q61 q75) :); have q109 := (@Transfer.Prog.models_push q75.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) (Stage.pi c) (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q54.run (q58.run (q75.run i)))))⟩) (fun
            (x67 : ShelfModel.Sample) => @Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run (q75.run x67)))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run (q75.run x67)))))).C)) (q2
            (q12.run (q17.run (q54.run (q58.run (q75.run x67)))))) (Fintype.ofFinite (q2 (q12.run (q17.run (q54.run (q58.run (q75.run x67))))))) (q13 (q17.run (q54.run (q58.run (q75.run x67)))))) q108 q107 :);
            have q110 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) (idx (Stage.pi c)) _ i _ (fun i => q55 (q58.run (q75.run i))) q109 (@Rep.reidx _ _ _ i _ (@Rep.reidx _ _ _ i q55 q56 q58) q75) :);
            have q111 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q101) _ q110 :); have q134 := (fun (q112 : ShelfModel.Stage) => have q132 := (fun (q113 : ShelfModel.Sample → Frame) (q114 : Rep q112 z.f q113) =>
            have q130 := (fun (q115 : Reidx q112) (q116 : (i : ShelfModel.Sample) → Ctx (Catalog.Sym (Catalog.tokens (q113 (q115.run i)).C))) (q117 : Rep q115.stage q70 q116) => have q118 := (Transfer.Prog.models_push _ (fun ρ => Frame)
            (fixed Frame) _ z.f _ (fun i => q113 (q115.run i)) (@Transfer.Prog.models_empty q115.stage) (Rep.reidx q114 q115) :); have q119 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym
            (Catalog.tokens ρ.2.C))) q7 _ q70 _ q116 q118 q117 :); have q120 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.I) _ _ q119 :); have q129 := (fun (q121 : Reidx q115.stage) (q122 : (i : ShelfModel.Sample) → (q116 (q121.run i)).I)
            (q123 : Rep q121.stage q73 q122) => have q124 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ z.f _ (fun i => q113 (q115.run (q121.run i))) (@Transfer.Prog.models_empty q121.stage) (Rep.reidx
            (Rep.reidx q114 q115) q121) :); have q125 := (Transfer.Prog.models_push _ (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 _ q70 _ (fun i => q116 (q121.run i)) q124 (@Rep.reidx _ q7 _ q70 q116 q117 q121) :);
            have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.2.I) q74 _ q73 _ q122 q125 q123 :); have q127 := (Transfer.Prog.rep_readType _ (fun ρ => Catalog.Slot (Catalog.tokens ρ.2.C)) _ _ q124 :);
            have q128 := (@Transfer.Prog.fits q121.stage ((ρ : (ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) × ρ.2.I) (fun ρ => Catalog.Slot (Catalog.tokens ρ.1.1.2.C)) (fun ρ => ρ.1.2.slot ρ.2)
            (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Frame) × Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) (fun ρ => ρ.2.I) q74 (Transfer.Prog.push ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7
            (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q70) q73) (slots z) (fun i => ⟨⟨⟨PUnit.unit, q113 (q115.run (q121.run i))⟩, q116 (q121.run i)⟩, q122 i⟩) q126 q127 :);
            (Transfer.doneBase q121.stage _ q128 :) :); (Transfer.discharge _ _ q74 _ _ q120 q129 :) :); (Transfer.discharge _ _ q7 _ _ (@Transfer.Prog.rep_readType q112 _ _ _ _ (@Transfer.Prog.models_push q112 (PUnit.{1}) _ _ _ z.f _ q113
            (@Transfer.Prog.models_empty q112) q114)) q130 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q112 (Type 2) Frame) q132 :) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => Type)
            (GermKit.U.standard Type) _ I _ (fun i => q2 (q12.run (q17.run (q54.run (q58.run (q75.run i)))))) (@Transfer.Prog.models_empty q75.stage) (@Rep.reidx _ _ _ I _ q64 q75) :); have q136 := (Transfer.Prog.rep_readType _ (fun ρ =>
            Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) _ _ q108 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Ctx (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run
            (q58.run (q75.run i)))))).C))) q135 q136 :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q15 _ c _ (fun i => q13 (q17.run (q54.run (q58.run (q75.run i))))) q137 q105 :);
            have q139 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q57 _ (fun i => q59 (q75.run i)) q138 (@Rep.reidx _ I _ q57 q59 q60 q75) :); have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 c q57) _ q139 :);
            have q141 := (@Transfer.Prog.models_push q75.stage ((_ : PUnit.{1}) × Frame) (fun ρ => Ctx (Catalog.Sym (Catalog.tokens ρ.2.C))) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Frame) (fixed Frame) Transfer.Prog.empty z.f) q70
            (fun i => ⟨PUnit.unit, q4 (q12.run (q17.run (q54.run (q58.run (q75.run i)))))⟩) (fun i => q13 (q17.run (q54.run (q58.run (q75.run i)))) (q59 (q75.run i))) q108 q140 :); have q142 := (Transfer.Prog.models_push _ (fun ρ =>
            ρ.2.I) q74 _ q73 _ q76 q141 q77 :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q134) _ q142 :); (Transfer.tr_eq _ _ (atSlot (Stage.pi c) i) (atSlot q70 q73) _ _ q111 q143 :) :);
            (@Transfer.tr_ex q58.stage q74 (fun i => (q13 (q17.run (q54.run (q58.run i))) (q59 i)).I) (fun k => atSlot (Stage.pi c) i = atSlot q70 k) (fun (x59 : ShelfModel.Sample) => fun (k : (q13 (q17.run (q54.run (q58.run x59)))
            (q59 x59)).I) => @Eq (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x59))))).C)) (@SlotList.slot (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x59))))).C)) (@Ctx.toSlotList
            (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x59))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x59))))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run
            (q54.run (q58.run x59))))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run (q58.run x59))))).C)) (q2 (q12.run (q17.run (q54.run (q58.run x59))))) (Fintype.ofFinite (q2 (q12.run (q17.run (q54.run
            (q58.run x59)))))) (q13 (q17.run (q54.run (q58.run x59)))))) (q55 (q58.run x59))) ((q13 (q17.run (q54.run (q58.run x59))) (q59 x59)).slot k)) q72 q145 :) :); have q148 := (@Transfer.tr_ex q54.stage I (fun i => q2 (q12.run
            (q17.run (q54.run i)))) (fun j => ∃ k, atSlot (Stage.pi c) i = atSlot (ieval c j) k) (fun (x42 : ShelfModel.Sample) => fun (j : q2 (q12.run (q17.run (q54.run x42)))) => @Exists ((q13 (q17.run (q54.run x42)) j).I) (fun (k : (q13
            (q17.run (q54.run x42)) j).I) => @Eq (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C)) (@SlotList.slot (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C)) (@Ctx.toSlotList
            (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C)) (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C)) (@Ctx.pi (Catalog.Slot (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C))
            (Catalog.Sym (Catalog.tokens (q4 (q12.run (q17.run (q54.run x42)))).C)) (q2 (q12.run (q17.run (q54.run x42)))) (Fintype.ofFinite (q2 (q12.run (q17.run (q54.run x42))))) (q13 (q17.run (q54.run x42))))) (q55 x42)) ((q13 (q17.run
            (q54.run x42)) j).slot k))) (Rep.reidx (Rep.reidx (Rep.reidx q3 q12) q17) q54) q147 :); have q151 := (fun (q149 : ShelfModel.Sample) => @q0 _ (q4 (q12.run (q17.run (q54.run q149)))) (q13 (q17.run (q54.run q149))) (q18
            (q54.run q149)) (q55 q149) :); (Transfer.doneBase q54.stage _ (Transfer.finish _ _ q148 q151) :) :); (Transfer.discharge _ _ (idx (Stage.pi c)) _ _ q53 q153 :) :); (Transfer.dischargeProof _ _ _ qi1 _ q16 q155 :) :);
            (Transfer.discharge _ _ q15 _ _ q11 q156 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Frame) q157 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q159 :)
          exact Transfer.doneClose _ _ q161); rename_i qc1 qc0; clear I pi qc1 qc0 c h B this i; intro I capture c _ i); exact ⟨i.1,i.2,rfl⟩
    rw [e]; exact (h j).awake k

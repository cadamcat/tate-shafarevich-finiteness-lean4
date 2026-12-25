-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.XTR.Tape
public import OAI.NumberTheory.RankCircuits.SQ.RawPts
public import OAI.NumberTheory.RankCircuits.NSA.RAvg
public import OAI.NumberTheory.RankCircuits.Leaf.NormalResidue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR
open NSA HX HX.Obj Growth

set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Internal temperature vectors indexed by bits. -/
abbrev Temp (I : NSA.Obj.{0}) := I ⟶ᵢ fixed ℝ

variable {I : NSA.Obj.{0}}

def tempZero (I : NSA.Obj.{0}) : Temp I :=
  Transfer.Prog.read ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Temp I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q10 := fun (q1 : ShelfModel.Stage) => have q8 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q7 := (@Transfer.Prog.fits q1 ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (fun ρ x => 0) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) (Temp I)
         (fun i => ⟨PUnit.unit, q2 i⟩) q4 q6 :); (Transfer.doneBase q1 _ q7 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q8 :)
       exact Transfer.doneClose _ _ q10))

open Classical in
def indicator (s : HFinset I) (c : ℝˢ := 1) : Temp I :=
  Transfer.Prog.read ((_ : (ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2)) × ℝ) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ i => if i ∈ (delta% (delta% ρ.1).2) then (delta% ρ.2) else 0) (Transfer.Prog.push
    ((ρ : (_ : PUnit.{1}) × Type) × Finset (delta% ρ.2)) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset (delta% ρ.2)) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) s) c) (Temp I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q21 := fun (q1 : ShelfModel.Stage) => have q19 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q17 := (fun (q4 : Reidx q1) (q5 : (i : ShelfModel.Sample) → Finset (q2 (q4.run i))) (q6 : Rep q4.stage s q5) =>
         have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :); have q10 := (Transfer.Prog.models_push _ (fun ρ =>
         Finset ρ.2) (HFinset I) _ s _ q5 q9 q6 :); have q12 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q9 (@Transfer.tr_std q4.stage Type ℝ) :);
         have q13 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q12 :); have q15 := (fun (q7 : ShelfModel.Sample → ℝ) (q8 : Rep q4.stage c q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
         (fixed ℝ) _ c _ q7 q10 q8 :); have q14 := (@Transfer.Prog.fits q4.stage ((_ : (ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) × ℝ) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => if i ∈ ρ.1.2 then ρ.2 else 0) (Transfer.Prog.push
         ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (HFinset I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) s) c) (Temp I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q4.run i)⟩, q5 i⟩, q7 i⟩) q11 q13 :); (Transfer.doneBase q4.stage _ q14 :) :); (Transfer.dischargeFixed _ _ _ _ _
         (@Transfer.tr_std q4.stage Type ℝ) q15 :) :); (Transfer.discharge _ _ (HFinset I) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ I _ q2 (@Transfer.Prog.models_empty q1) q3)) q17 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q19 :)
       exact Transfer.doneClose _ _ q21))

/-- Reindex: bit at i moves to g i. -/
def spin (g : HPerm I) (v : Temp I) : Temp I :=
  Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ => (delta% (delta% (delta% ρ.1).1).2) → ℝ) (fun ρ i => (delta% (delta% ρ.1).2) (DFunLike.coe
    (Equiv.symm (delta% ρ.2)) i)) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    (delta% ρ.2) → ℝ) (Temp I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) v) g) (Temp I) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q26 := fun (q1 : ShelfModel.Stage) => have q24 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q23 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2
         (q7.run i)) q10 (Rep.reidx q3 q7) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :); have q22 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) ≃ q2 (q7.run
         (q13.run i))) (q15 : Rep q13.stage g q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Temp I) _ v _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 ≃ ρ.1.2)
         (HPerm I) _ g _ q14 q17 q15 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q16 (@Transfer.tr_std q13.stage Type ℝ) :); have q20 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q19 :); have q21 := (@Transfer.Prog.fits q13.stage ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.1.2 → ℝ) (fun ρ i => ρ.1.2 (DFunLike.coe (Equiv.symm ρ.2) i))
         (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) (fun ρ => ρ.1.2 ≃ ρ.1.2) (HPerm I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → ℝ) (Temp I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
         (GermKit.U.standard Type) Transfer.Prog.empty I) v) g) (Temp I) (fun i => ⟨⟨⟨PUnit.unit, q2 (q7.run (q13.run i))⟩, q8 (q13.run i)⟩, q14 i⟩) q18 q20 :); (Transfer.doneBase q13.stage _ q21 :) :); (Transfer.discharge _ _
         (HPerm I) _ _ q12 q22 :) :); (Transfer.discharge _ _ (Temp I) _ _ q6 q23 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q24 :)
       exact Transfer.doneClose _ _ q26))

/-- Gaussian SD of score displacement. -/
def sigma (v w : Temp I) : ℝˢ :=
  @Transfer.Prog.read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% ρ.1).2) → ℝ)) (fun ρ => ℝ) (fun (ρ : (ρ : (ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) × ((delta% (delta% ρ.1).2) → ℝ)) => @Real.sqrt
    (@HMul.hMul ℝ ℝ ℝ _ (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ (by
      (set_option backward.isDefEq.respectTransparency false in
       exact @Nat.instAtLeastTwoHAddOfNat _
         (@Nat.instNeZeroSucc 0)))))) (∑' (i : (delta% (delta% (delta% ρ.1).1).2)), ((delta% (delta% ρ.1).2) i - (delta% ρ.2) i) ^ 2))) (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Type) × ((delta% ρ.2) → ℝ)) (fun ρ => (delta% (delta% ρ.1).2) → ℝ) (Temp I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => (delta% ρ.2) → ℝ) (Temp I) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) v) w) (fixed ℝ) (by
      (set_option backward.isDefEq.respectTransparency false in
       have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q25 := fun (q1 : ShelfModel.Stage) => have q23 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 I q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ q2
         (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q4 (@Transfer.tr_std q1 Type ℝ) :); have q6 := (Transfer.Prog.rep_readType _
         (fun ρ => ρ.1.2 → ρ.2) _ _ q5 :); have q22 := (fun (q7 : Reidx q1) (q8 : (i : ShelfModel.Sample) → q2 (q7.run i) → ℝ) (q9 : Rep q7.stage v q8) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type)
         (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run i)) (@Transfer.Prog.models_empty q7.stage) (Rep.reidx q3 q7) :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ (fixed ℝ) _ (fun i => ℝ) q10
         (@Transfer.tr_std q7.stage Type ℝ) :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q21 := (fun (q13 : Reidx q7.stage) (q14 : (i : ShelfModel.Sample) → q2 (q7.run (q13.run i)) → ℝ)
         (q15 : Rep q13.stage w q14) => have q16 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ I _ (fun i => q2 (q7.run (q13.run i))) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx
         (Rep.reidx q3 q7) q13) :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ρ.2 → ℝ) (Temp I) _ v _ (fun i => q8 (q13.run i)) q16 (Rep.reidx q9 q13) :); have q18 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ℝ)
         (Temp I) _ w _ q14 q17 q15 :); have q20 := (Transfer.Prog.fits _ (fun ρ => ℝ) ((fun ρ => √(Real.log 2 * ∑' (i : ρ.1.1.2), (ρ.1.2 i - ρ.2 i) ^ 2) : ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → ℝ)) × (ρ.1.2 → ℝ) → ℝ)) :) _
         (fixed ℝ) _ q18 (@Transfer.tr_std q13.stage Type ℝ) :); (Transfer.doneBase q13.stage _ q20 :) :); (Transfer.discharge _ _ (Temp I) _ _ q12 q21 :) :); (Transfer.discharge _ _ (Temp I) _ _ q6 q22 :) :);
         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q23 :)
       exact Transfer.doneClose _ _ q25))

/--
Through f, Gaussian flag field. Temperature index over all internal
vectors, statistics accurate for moderate inputs and shifts.
`rms` bound is a box radius, separately specified.
-/
structure Cert (V : C.Obj) [HFinite I] (f : Scale) (rms : ℝˢ) (n : ℕˢ) (menu : Menu I) where
  flag : Temp I → Lane I n → V.Flag
  legal : Legal flag
  zero (l) : flag (tempZero I) l = 0
  box (v l) : (flag v l).box rms
  law {v w : Temp I} {a : ℝˢ}
      (mv : ∀ i, f.Mod (v i)) (mw : ∀ i, f.Mod (w i)) (ma : f.Mod a) :
    ((ravg fun l => ((flag v l).tail (flag w l) (G.res a))^2) / V.dim).val
      =ₐ[f.v] Normal.htail (sigma v w) a ^ 2
  cov {v : Temp I} (mv : ∀ i, f.Mod (v i)) (g : HPerm I) :
    f.Tiny ((ravg fun l =>
      ((flag (spin g v) (relay (sew g) l)).d (flag v l))^2) / V.dim).val
  keep_pos (s g) (want : g ∈ menu) (k : Preserves g s) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s) (relay g l)).d (flag (indicator s) l))^2) / V.dim).val
  keep_neg (s g) (want : g ∈ menu) (k : Preserves g (oppSet s)) :
    f.Tiny ((ravg fun l =>
      ((flag (indicator s (-1)) (relay g l)).d (flag (indicator s (-1)) l))^2) / V.dim).val


end OAI.NumberTheory.RankCircuits.XTR

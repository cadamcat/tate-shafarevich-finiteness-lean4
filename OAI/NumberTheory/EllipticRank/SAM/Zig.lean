-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.SAM.Price
public import OAI.NumberTheory.EllipticRank.SAM.Turn

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.SAM
open OAI.NumberTheory.RankCircuits NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : HX.Sig G} {C : HX G kx} {V : C.Obj}

namespace Zig

abbrev Tile (U I : NSA.Obj.{0}) := U ×ᵢ (I ×ᵢ I)
abbrev Key (J : NSA.Obj.{0}) := J ×ᵢ (Bit ×ᵢ Bit)

namespace Std
variable {U I J : Type}

def turn (p : U → Equiv.Perm I) : Equiv.Perm (U × I × I) where
  toFun x := (x.1,x.2.1,p x.1 x.2.2)
  invFun x := (x.1,x.2.1,(p x.1).symm x.2.2)
  left_inv x := by simp
  right_inv x := by simp

def move (p : U → Equiv.Perm I) (c : J → Equiv.Perm U) (k : J × Bool × Bool) :
    Equiv.Perm (U × I × I) :=
  if k.2.1 then turn p
  else if k.2.2 then (Equiv.refl U).prodCongr (.prodComm ..)
  else (c k.1).prodCongr (.refl _)

end Std

variable {U I J : NSA.Obj.{0}}

/-- Cloud U indexes old permutations p. New net on tile (cloud and
two ground locations): move in cloud expander, swap ground locations,
or use old permutation on last location. -/
def move (p : Net I U) (c : Net U J) : Net (Tile U I) (Key J) :=
  Transfer.Prog.read ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) × ((delta% (delta% ρ.1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)))
    (fun ρ => (delta% (delta% (delta% ρ.1).1).2) × Bool × Bool → Equiv.Perm ((delta% (delta% (delta% (delta% (delta% ρ.1).1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2) × (delta% (delta% (delta% (delta% ρ.1).1).1).2)))
    (fun ρ => Std.move (delta% (delta% ρ.1).2) (delta% ρ.2)) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × ((delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2))) (fun ρ =>
    (delta% (delta% ρ.1).2) → (delta% (delta% (delta% (delta% ρ.1).1).1).2) ≃ (delta% (delta% (delta% (delta% ρ.1).1).1).2)) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ =>
    (delta% (delta% (delta% ρ.1).1).2) → (delta% (delta% ρ.1).2) ≃ (delta% (delta% ρ.1).2)) (Net I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) I) J) p) c) (Net (Tile U I) (Key J)) (by
      (set_option backward.isDefEq.respectTransparency false in
       let q4 := GermKit.U.standard Type
       have q55 := fun (q1 : ShelfModel.Stage) => have q53 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q7 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2 (@Transfer.Prog.models_empty q1) q3 :);
         have q51 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q8 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 (@Transfer.Prog.models_empty q1) q6 :); have q9 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ I _ q5 q8 q6 :); have q10 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q9 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q7 q10 :);
         have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q11 :); have q50 := (fun (q13 : Reidx q1) (q14 : (i : ShelfModel.Sample) → q2 (q13.run i) → q5 (q13.run i) ≃ q5 (q13.run i)) (q15 : Rep q13.stage p q14) =>
         have q19 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q13.run i)) (@Transfer.Prog.models_empty q13.stage) (Rep.reidx q3 q13) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i =>
         q2 (q13.run i)) q19 (Rep.reidx q3 q13) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q48 := (fun (q16 : ShelfModel.Sample → Type) (q17 : Rep q13.stage J q16) =>
         have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q16 (@Transfer.Prog.models_empty q13.stage) q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 (q13.run i) ≃ q2
         (q13.run i)) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q47 := (fun (q24 : Reidx q13.stage) (q25 : (i : ShelfModel.Sample) → q16 (q24.run i) → q2 (q13.run (q24.run i)) ≃ q2
         (q13.run (q24.run i))) (q26 : Rep q24.stage c q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q13.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx
         (Rep.reidx q3 q13) q24) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q13.run (q24.run i))) q27 (Rep.reidx (Rep.reidx q6 q13) q24) :); have q29 := (Transfer.Prog.models_push _ (fun ρ =>
         Type) q4 _ J _ (fun i => q16 (q24.run i)) q28 (Rep.reidx q17 q24) :); have q30 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q14 (q24.run i)) q29 (@Rep.reidx _ _ _ p q14 q15 q24) :);
         have q31 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ q25 q30 q26 :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q16 (q24.run i))
         (@Transfer.Prog.models_empty q24.stage) (Rep.reidx q17 q24) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Type Bool) :);
         have q34 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q33 (@Transfer.tr_std q24.stage Type Bool) :); have q35 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q34 :);
         have q36 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (ProdObj Bit Bit) _ (fun i => Bool × Bool) q32 q35 :); have q37 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q36 :);
         have q38 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q16 (q24.run i) × Bool × Bool) (@Transfer.Prog.models_empty q24.stage) q37 :); have q39 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _
         (ProdObj I I) _ (fun i => q5 (q13.run (q24.run i)) × q5 (q13.run (q24.run i))) q27 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _
         (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx q6 q13) q24)) (Rep.reidx (Rep.reidx q6 q13) q24))) :); have q40 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q39 :);
         have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tile U I) _ (fun i => q2 (q13.run (q24.run i)) × q5 (q13.run (q24.run i)) × q5 (q13.run (q24.run i))) (@Transfer.Prog.models_empty q24.stage) q40 :);
         have q42 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Tile U I) _ (fun i => q2 (q13.run (q24.run i)) × q5 (q13.run (q24.run i)) × q5 (q13.run (q24.run i))) q41 q40 :); have q43 := (Transfer.Prog.rep_readType _ (fun ρ =>
         ρ.1.2 ≃ ρ.2) _ _ q42 :); have q44 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm (Tile U I)) _ (fun i => q2 (q13.run (q24.run i)) × q5 (q13.run (q24.run i)) × q5 (q13.run (q24.run i)) ≃ q2 (q13.run (q24.run i)) × q5
         (q13.run (q24.run i)) × q5 (q13.run (q24.run i))) q38 q43 :); have q45 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q44 :); have q46 := (@Transfer.Prog.fits q24.stage
         ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.2 × Bool × Bool → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2 × ρ.1.1.1.2)) (fun ρ =>
         Std.move ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push
         ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
         Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) I) J) p) c) (Net (Tile U I) (Key J)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q2 (q13.run (q24.run i))⟩, q5 (q13.run (q24.run i))⟩, q16 (q24.run i)⟩, q14
         (q24.run i)⟩, q25 i⟩) q31 q45 :); (Transfer.doneBase q24.stage _ q46 :) :); (Transfer.discharge _ _ (Net U J) _ _ q23 q47 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q13.stage (Type 1) Type) q48 :) :);
         (Transfer.discharge _ _ (Net I U) _ _ q12 q50 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q51 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q53 :)
       exact Transfer.doneClose _ _ q55))

def point (u : U) (i j : I) : Tile U I := ipair u (ipair i j)

variable [Testable U] [Nonempty U] [Testable I] [Nonempty I] [Testable J] [Nonempty J]

variable (F : Tile U I → V.Flag)

def air := ravg fun i => ravg fun j => variance fun u => F (point u i j)
def land := ravg fun u => ravg fun i => variance fun j => F (point u i j)

def swap := ravg fun u => ravg fun i =>
  gap (fun j => F (point u j i)) (fun j => F (point u i j))
def turn (p : Net I U) := ravg fun u => ravg fun i => ravg fun j =>
  (F (point u i j)).d (F (point u i (p u j))) ^ 2
def sky (c : Net U J) := ravg fun i => ravg fun j => edge c fun u => F (point u i j)

set_option maxHeartbeats 4000000 in
theorem split (l : Legal F) :
    variance F ≤ 12 * land F + 64 * swap F + 2 * air F := by
  apply (variance_pair (l := by exact fun I => l I) F).trans
  apply add_le_add
  · unfold land swap; (suffices q0 : ∀ (i : NSA.Obj.El U), (2 * variance fun j => F (ipair i j)) ≤ (12 * ravg fun i_1 => variance fun j => F (point i i_1 j)) + 64 * ravg fun i_1 => gap (fun j => F (point i j i_1)) fun j => F
                         (point i i_1 j) from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 qi3 qi4
                          let q4 : (Space.{1}) := internalSpace Dyn
                          let q6 := ProdObj I I
                          have q22 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                          let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) q6
                          have q30 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) q6 q1 :); have q8 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q7 :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @testable_prod _ _ qi3 qi3 :);
                            have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => @instNonemptyElProdObj _ _ qi4 qi4 :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 q13
                            (plot_proof q13) :); have q28 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El q6) (q18 : Plot q17) => have q21 := (fun (q19 : NSA.Obj.El q15.obj) =>
                            @ipair._proof_1 U q6 (q2 (ieval q16 q19)) (q17 q19) :); have q24 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q15) (plot_id q15) :); have q25 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
                            (@legal_auto _ _ _ q22 q23 q15) (Plot.app (Plot.asLegal q3 q15) q24) :); have q26 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q25 q18 :); (@Plot.app _ _ _ _ _ _ _ _ (l q15) (fun i => ipair (q2 (ieval q16 i))
                            (q17 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q26) :) :); have q29 := (@plot_fun q1 (fun i => NSA.Obj.El q6) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn q6) (fun i x =>
                            Flag.instLawSpace) (fun i j => F (ipair (q2 i) j)) q28 :); (Plot.app q14 q29 :)
                          let q31 := Space.witness q4
                          have q32 := @testable_prod _ _ qi3 qi3
                          have q33 := @instNonemptyElProdObj _ _ qi4 qi4
                          have q34 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun j => F (ipair i j)) q30
                          have q35 := @instHFiniteOfTestable _ qi1
                          let q36 := HDist.measure (HDist.unif U)
                          have q37 := @HMeasure.slim_of_testable _ q36 qi1
                          have q38 := @instModMassMeasure U G (HDist.unif U)
                          have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q36) (fun i => variance fun j => F (ipair i j)) q34
                          have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q80 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                          have q89 := fun (q41 : Probe) (q42 : NSA.Obj.El q41.obj → NSA.Obj.El U) (q43 : Plot q42) => have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q41 :); have q46 := (plot_proof (fun
                            (q45 : NSA.Obj.El q41.obj) => qi3) :); have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q41) q44) (fun (q45 : NSA.Obj.El q41.obj) => qi3) q46 :); have q49 := (fun (q48 : NSA.Obj.El q41.obj) =>
                            @instHFiniteOfTestable _ qi3 :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ q47 q49 (plot_proof q49) :); have q52 := (plot_proof (fun (q51 : NSA.Obj.El q41.obj) => qi4) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ q50
                            (fun (q51 : NSA.Obj.El q41.obj) => qi4) q52 :); have q87 := (fun (q54 : Probe) (q55 : NSA.Obj.El (Arr q54.obj q41.obj)) (q56 : NSA.Obj.El q54.obj → NSA.Obj.El I) (q57 : Plot q56) => have q58 := (@legal_auto _ _ _
                            (@Obj.instAllLegal G kx C) V q54 :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q54 :); have q60 := (Plot.app (Plot.app (@legal_variance G kx C q54) q58) q59 :);
                            have q62 := (plot_proof (fun (q61 : NSA.Obj.El q54.obj) => qi3) :); have q63 := (@Plot.app _ _ _ _ _ _ _ _ q60 (fun (q61 : NSA.Obj.El q54.obj) => qi3) q62 :); have q65 := (plot_proof (fun
                            (q64 : NSA.Obj.El q54.obj) => qi4) :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ q63 (fun (q64 : NSA.Obj.El q54.obj) => qi4) q65 :); have q85 := (fun (q67 : Probe) (q68 : NSA.Obj.El (Arr q67.obj q54.obj))
                            (q69 : NSA.Obj.El q67.obj → NSA.Obj.El I) (q70 : Plot q69) => have q73 := (fun (q71 : NSA.Obj.El q67.obj) => @ipair._proof_1 U q6 (q42 (ieval q55 (ieval q68 q71))) (ipair (q56 (ieval q68 q71)) (q69 q71)) :);
                            have q74 := (Plot.app (@legal_ieval_const q67.obj q54.obj q68 q67) (plot_id q67) :); have q75 := (Plot.app (@legal_ieval_const q54.obj q41.obj q55 q67) q74 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ =>
                            ρ.1.2) (@legal_auto _ _ _ q22 q23 q67) (Plot.app (Plot.asLegal q43 q67) q75) :); have q79 := (fun (q77 : NSA.Obj.El q67.obj) => @ipair._proof_1 I I (q56 (ieval q68 q77)) (q69 q77) :);
                            have q81 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q22 q80 q67) (Plot.app (Plot.asLegal q57 q67) q74) :); have q82 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q81 q70 :);
                            have q83 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q56 (ieval q68 i)) (q69 i)) q76 (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q82) :); (@Plot.app _ _ _ _ _ _ _ _ (l q67) (fun i =>
                            point (q42 (ieval q55 (ieval q68 i))) (q56 (ieval q68 i)) (q69 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q73 q83) :) :); have q86 := (@plot_fun q54 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4
                            (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point (q42 (ieval q55 i)) (q56 i) j)) q85 :); (Plot.app q66 q86 :) :); have q88 := (@plot_fun q41 (fun i =>
                            NSA.Obj.El I) (fun i x => Scale.R G) q4 q31 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => variance fun j => F (point (q42 i) i_1 j)) q87 :);
                            (Plot.app q53 q88 :)
                          have q90 := @instHFiniteOfTestable _ qi3
                          have q91 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => variance fun j => F (point i i_1 j)) q89
                          have q92 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q36) (fun i => ravg fun i_1 => variance fun j => F (point i i_1 j)) q91
                          have q93 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
                          have q160 := fun (q94 : Probe) (q95 : NSA.Obj.El q94.obj → NSA.Obj.El U) (q96 : Plot q95) => have q97 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q94 :); have q99 := (plot_proof (fun
                            (q98 : NSA.Obj.El q94.obj) => qi3) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q94) q97) (fun (q98 : NSA.Obj.El q94.obj) => qi3) q99 :); have q102 := (plot_proof (fun
                            (q101 : NSA.Obj.El q94.obj) => q90) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q94.obj) => q90) q102 :); have q105 := (plot_proof (fun (q104 : NSA.Obj.El q94.obj) => qi4) :);
                            have q106 := (@Plot.app _ _ _ _ _ _ _ _ q103 (fun (q104 : NSA.Obj.El q94.obj) => qi4) q105 :); have q158 := (fun (q107 : Probe) (q108 : NSA.Obj.El (Arr q107.obj q94.obj))
                            (q109 : NSA.Obj.El q107.obj → NSA.Obj.El I) (q110 : Plot q109) => have q111 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q107 :); have q112 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) I q107 :); have q113 := (Plot.app (Plot.app (@legal_gap G kx C q107) q111) q112 :); have q115 := (plot_proof (fun (q114 : NSA.Obj.El q107.obj) => qi3) :);
                            have q116 := (@Plot.app _ _ _ _ _ _ _ _ q113 (fun (q114 : NSA.Obj.El q107.obj) => qi3) q115 :); have q118 := (plot_proof (fun (q117 : NSA.Obj.El q107.obj) => qi4) :); have q119 := (@Plot.app _ _ _ _ _ _ _ _ q116
                            (fun (q117 : NSA.Obj.El q107.obj) => qi4) q118 :); have q137 := (fun (q120 : Probe) (q121 : NSA.Obj.El (Arr q120.obj q107.obj)) (q122 : NSA.Obj.El q120.obj → NSA.Obj.El I) (q123 : Plot q122) => have q126 := (fun
                            (q124 : NSA.Obj.El q120.obj) => @ipair._proof_1 U q6 (q95 (ieval q108 (ieval q121 q124))) (ipair (q122 q124) (q109 (ieval q121 q124))) :); have q127 := (Plot.app (@legal_ieval_const q120.obj q107.obj q121 q120)
                            (plot_id q120) :); have q128 := (Plot.app (@legal_ieval_const q107.obj q94.obj q108 q120) q127 :); have q129 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q22 q23 q120) (Plot.app
                            (Plot.asLegal q96 q120) q128) :); have q132 := (fun (q130 : NSA.Obj.El q120.obj) => @ipair._proof_1 I I (q122 q130) (q109 (ieval q121 q130)) :); have q133 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
                            (@legal_auto _ _ _ q22 q80 q120) q123 :); have q134 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q133 (Plot.app (Plot.asLegal q110 q120) q127) :); have q135 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _
                            (fun i => ipair (q122 i) (q109 (ieval q121 i))) q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q132 q134) :); (@Plot.app _ _ _ _ _ _ _ _ (l q120) (fun i => point (q95 (ieval q108 (ieval q121 i))) (q122 i) (q109
                            (ieval q121 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q126 q135) :) :); have q138 := (@plot_fun q107 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I)
                            (fun i x => Flag.instLawSpace) (fun i j => F (point (q95 (ieval q108 i)) j (q109 i))) q137 :); have q156 := (fun (q139 : Probe) (q140 : NSA.Obj.El (Arr q139.obj q107.obj))
                            (q141 : NSA.Obj.El q139.obj → NSA.Obj.El I) (q142 : Plot q141) => have q145 := (fun (q143 : NSA.Obj.El q139.obj) => @ipair._proof_1 U q6 (q95 (ieval q108 (ieval q140 q143))) (ipair (q109 (ieval q140 q143))
                            (q141 q143)) :); have q146 := (Plot.app (@legal_ieval_const q139.obj q107.obj q140 q139) (plot_id q139) :); have q147 := (Plot.app (@legal_ieval_const q107.obj q94.obj q108 q139) q146 :);
                            have q148 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q22 q23 q139) (Plot.app (Plot.asLegal q96 q139) q147) :); have q151 := (fun (q149 : NSA.Obj.El q139.obj) => @ipair._proof_1 I I (q109
                            (ieval q140 q149)) (q141 q149) :); have q152 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q22 q80 q139) (Plot.app (Plot.asLegal q110 q139) q146) :); have q153 := (Transfer.Prog.plot_push _
                            (fun ρ => ρ.1.2) q152 q142 :); have q154 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q109 (ieval q140 i)) (q141 i)) q148 (@Transfer.Prog.plot_read _ _ _ _ _ _ q151 q153) :);
                            (@Plot.app _ _ _ _ _ _ _ _ (l q139) (fun i => point (q95 (ieval q108 (ieval q140 i))) (q109 (ieval q140 i)) (q141 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q145 q154) :) :); have q157 := (@plot_fun q107 (fun i =>
                            NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point (q95 (ieval q108 i)) (q109 i) j)) q156 :); (Plot.app
                            (Plot.app q119 q138) q157 :) :); have q159 := (@plot_fun q94 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q31 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun i i_1 => gap (fun j => F (point (q95 i) j i_1)) fun j => F (point (q95 i) i_1 j)) q158 :); (Plot.app q106 q159 :)
                          have q161 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q31 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => gap (fun j => F (point i j i_1))
                            fun j => F (point i i_1 j)) q160
                          have q162 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q36) (fun i => ravg fun i_1 => gap (fun j => F (point i j i_1)) fun j => F (point i i_1 j)) q161
                          have q163 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
                          have q164 := Sums.add _ (Sums.mul_left _ 12 q92) (Sums.mul_left _ 64 q162)
                          have q165 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q37 q38 _ (@instSupportSupp U q36)
                          have q166 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.mul_left _ 2 q39) q164 True.intro q0)); intro u
    let g (z : I ×ᵢ I) := F (ipair u z)
    apply le_trans (mul_le_mul_of_nonneg_left (variance_pair (l := by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
      ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) u) J) ‹Plot x›))) g) (by norm_num))
    (suffices q0 : ∀ (i : NSA.Obj.El I), 2 * ((2 * variance fun j => g (ipair i j)) + 2 * variance fun i_1 => g (ipair i_1 i)) ≤ (12 * variance fun j => F (point u i j)) + 64 * gap (fun j => F (point u j i)) fun j => F (point u i j) from
       (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2
        let q4 : (Space.{1}) := internalSpace Dyn
        let q18 := ProdObj I I
        have q21 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
        let q22 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
          (GermKit.U.standard Type) Transfer.Prog.empty U) q18) u
        have q26 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
        let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
        have q35 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) =>
          qi1)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q33 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q20 := (fun (q17 : NSA.Obj.El q13.obj) => @ipair._proof_1 U q18 u (ipair (q2 (ieval q14 q17)) (q15 q17)) :); have q25 := (fun
          (q23 : NSA.Obj.El q13.obj) => @ipair._proof_1 I I (q2 (ieval q14 q23)) (q15 q23) :); have q28 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
          (@legal_auto _ _ _ q26 q27 q13) (Plot.app (Plot.asLegal q3 q13) q28) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q29 q16 :); have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2
          (ieval q14 i)) (q15 i)) (@legal_auto _ _ _ q21 q22 q13) (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q30) :); (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => ipair u (ipair (q2 (ieval q14 i)) (q15 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q31) :) :); have q34 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => g
          (ipair (q2 i) j)) q33 :); (Plot.app q12 q34 :)
        let q36 := Space.witness q4
        have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun j => g (ipair i j)) q35
        have q38 := @instHFiniteOfTestable _ qi1
        let q39 := HDist.measure (HDist.unif I)
        have q40 := @HMeasure.slim_of_testable _ q39 qi1
        have q41 := @instModMassMeasure I G (HDist.unif I)
        have q42 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q39) (fun i => variance fun j => g (ipair i j)) q37
        have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q73 := fun (q44 : Probe) (q45 : NSA.Obj.El q44.obj → NSA.Obj.El I) (q46 : Plot q45) => have q47 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q44 :); have q48 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q44 :); have q49 := (Plot.app (Plot.app (@legal_variance G kx C q44) q47) q48 :); have q51 := (plot_proof (fun (q50 : NSA.Obj.El q44.obj) => qi1) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 (fun
          (q50 : NSA.Obj.El q44.obj) => qi1) q51 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q44.obj) => qi2) :); have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q44.obj) => qi2) q54 :); have q71 := (fun
          (q56 : Probe) (q57 : NSA.Obj.El (Arr q56.obj q44.obj)) (q58 : NSA.Obj.El q56.obj → NSA.Obj.El I) (q59 : Plot q58) => have q62 := (fun (q60 : NSA.Obj.El q56.obj) => @ipair._proof_1 U q18 u (ipair (q58 q60) (q45
          (ieval q57 q60))) :); have q65 := (fun (q63 : NSA.Obj.El q56.obj) => @ipair._proof_1 I I (q58 q63) (q45 (ieval q57 q63)) :); have q66 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q26 q27 q56) q59 :);
          have q67 := (Plot.app (@legal_ieval_const q56.obj q44.obj q57 q56) (plot_id q56) :); have q68 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q66 (Plot.app (Plot.asLegal q46 q56) q67) :); have q69 := (@Transfer.Prog.plot_push _ _
          (fun ρ => ρ.1.2) _ _ (fun i => ipair (q58 i) (q45 (ieval q57 i))) (@legal_auto _ _ _ q21 q22 q56) (@Transfer.Prog.plot_read _ _ _ _ _ _ q65 q68) :); (@Plot.app _ _ _ _ _ _ _ _ (l q56) (fun i => ipair u (ipair (q58 i) (q45
          (ieval q57 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q62 q69) :) :); have q72 := (@plot_fun q44 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
          Flag.instLawSpace) (fun i i_1 => g (ipair i_1 (q45 i))) q71 :); (Plot.app q55 q72 :)
        have q74 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun i_1 => g (ipair i_1 i)) q73
        have q75 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q39) (fun i => variance fun i_1 => g (ipair i_1 i)) q74
        have q76 := Sums.add _ (Sums.mul_left _ 2 q42) (Sums.mul_left _ 2 q75)
        have q106 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El I) (q79 : Plot q78) => have q80 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q77 :); have q81 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q77 :); have q82 := (Plot.app (Plot.app (@legal_variance G kx C q77) q80) q81 :); have q84 := (plot_proof (fun (q83 : NSA.Obj.El q77.obj) => qi1) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun
          (q83 : NSA.Obj.El q77.obj) => qi1) q84 :); have q87 := (plot_proof (fun (q86 : NSA.Obj.El q77.obj) => qi2) :); have q88 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q77.obj) => qi2) q87 :); have q104 := (fun
          (q89 : Probe) (q90 : NSA.Obj.El (Arr q89.obj q77.obj)) (q91 : NSA.Obj.El q89.obj → NSA.Obj.El I) (q92 : Plot q91) => have q95 := (fun (q93 : NSA.Obj.El q89.obj) => @ipair._proof_1 U q18 u (ipair (q78 (ieval q90 q93))
          (q91 q93)) :); have q98 := (fun (q96 : NSA.Obj.El q89.obj) => @ipair._proof_1 I I (q78 (ieval q90 q96)) (q91 q96) :); have q99 := (Plot.app (@legal_ieval_const q89.obj q77.obj q90 q89) (plot_id q89) :);
          have q100 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q26 q27 q89) (Plot.app (Plot.asLegal q79 q89) q99) :); have q101 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q100 q92 :);
          have q102 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q78 (ieval q90 i)) (q91 i)) (@legal_auto _ _ _ q21 q22 q89) (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q101) :); (@Plot.app _ _ _ _ _ _ _ _ (l q89)
          (fun i => point u (q78 (ieval q90 i)) (q91 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q95 q102) :) :); have q105 := (@plot_fun q77 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i =>
          instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point u (q78 i) j)) q104 :); (Plot.app q88 q105 :)
        have q107 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun j => F (point u i j)) q106
        have q108 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q39) (fun i => variance fun j => F (point u i j)) q107
        have q109 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
        have q156 := fun (q110 : Probe) (q111 : NSA.Obj.El q110.obj → NSA.Obj.El I) (q112 : Plot q111) => have q113 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q110 :); have q114 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) I q110 :); have q115 := (Plot.app (Plot.app (@legal_gap G kx C q110) q113) q114 :); have q117 := (plot_proof (fun (q116 : NSA.Obj.El q110.obj) => qi1) :); have q118 := (@Plot.app _ _ _ _ _ _ _ _ q115
          (fun (q116 : NSA.Obj.El q110.obj) => qi1) q117 :); have q120 := (plot_proof (fun (q119 : NSA.Obj.El q110.obj) => qi2) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ q118 (fun (q119 : NSA.Obj.El q110.obj) => qi2) q120 :);
          have q137 := (fun (q122 : Probe) (q123 : NSA.Obj.El (Arr q122.obj q110.obj)) (q124 : NSA.Obj.El q122.obj → NSA.Obj.El I) (q125 : Plot q124) => have q128 := (fun (q126 : NSA.Obj.El q122.obj) => @ipair._proof_1 U q18 u (ipair
          (q124 q126) (q111 (ieval q123 q126))) :); have q131 := (fun (q129 : NSA.Obj.El q122.obj) => @ipair._proof_1 I I (q124 q129) (q111 (ieval q123 q129)) :); have q132 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
          (@legal_auto _ _ _ q26 q27 q122) q125 :); have q133 := (Plot.app (@legal_ieval_const q122.obj q110.obj q123 q122) (plot_id q122) :); have q134 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q132 (Plot.app
          (Plot.asLegal q112 q122) q133) :); have q135 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q124 i) (q111 (ieval q123 i))) (@legal_auto _ _ _ q21 q22 q122)
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q131 q134) :); (@Plot.app _ _ _ _ _ _ _ _ (l q122) (fun i => point u (q124 i) (q111 (ieval q123 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q135) :) :); have q138 := (@plot_fun q110
          (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point u j (q111 i))) q137 :); have q154 := (fun (q139 : Probe)
          (q140 : NSA.Obj.El (Arr q139.obj q110.obj)) (q141 : NSA.Obj.El q139.obj → NSA.Obj.El I) (q142 : Plot q141) => have q145 := (fun (q143 : NSA.Obj.El q139.obj) => @ipair._proof_1 U q18 u (ipair (q111 (ieval q140 q143))
          (q141 q143)) :); have q148 := (fun (q146 : NSA.Obj.El q139.obj) => @ipair._proof_1 I I (q111 (ieval q140 q146)) (q141 q146) :); have q149 := (Plot.app (@legal_ieval_const q139.obj q110.obj q140 q139) (plot_id q139) :);
          have q150 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q26 q27 q139) (Plot.app (Plot.asLegal q112 q139) q149) :); have q151 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q150 q142 :);
          have q152 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q111 (ieval q140 i)) (q141 i)) (@legal_auto _ _ _ q21 q22 q139) (@Transfer.Prog.plot_read _ _ _ _ _ _ q148 q151) :); (@Plot.app _ _ _ _ _ _ _ _
          (l q139) (fun i => point u (q111 (ieval q140 i)) (q141 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q145 q152) :) :); have q155 := (@plot_fun q110 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i =>
          instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point u (q111 i) j)) q154 :); (Plot.app (Plot.app q121 q138) q155 :)
        have q157 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q36 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gap (fun j => F (point u j i)) fun j => F (point u i j)) q156
        have q158 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q39) (fun i => gap (fun j => F (point u j i)) fun j => F (point u i j)) q157
        have q159 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
        have q160 := Sums.add _ (Sums.mul_left _ 12 q108) (Sums.mul_left _ 64 q158)
        have q161 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q40 q41 _ (@instSupportSupp I q39)
        have q162 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ (Sums.mul_left _ 2 q76) q160 True.intro q0)); intro i
    have h := variance_slack (lF := by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) u) J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) J) ‹Plot x›) (legal_auto i J)))))) (lH := by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) u) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) i) J) ‹Plot x›))))) (fun j => F (point u j i)) (fun j => F (point u i j))
      (a:=1/2) (by norm_num)
    unfold g point at *
    linarith only [h]
  · rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_variance J) (legal_auto V J)) (legal_auto U J)) (plot_proof fun i => ‹Testable U›)) (plot_proof fun i => ‹Nonempty
                              (NSA.Obj.El U)›)) (plot_fun fun J_1 r x_1 a => Plot.app (l J_1) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
      (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
      (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_1) ‹Plot x_1›) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
      (legal_ieval_const r J_1) (plot_id J_1))))))) _]; exact le_rfl

variable (p : Net I U) (c : Net U J) (l : Legal F)

-- sky reorder
theorem sky_eq (l : Legal F) : sky F c =
    ravg fun s => ravg fun u => ravg fun i => ravg fun j =>
      (F (point u i j)).d (F (point (c s u) i j)) ^ 2 := by
  unfold sky edge
  -- blocks (i,j) (s,u)
  rw [ravg_blocks (l := by exact fun I_1 => plot_fun fun J_1 r x a => plot_fun fun J_2 r x_1 a => plot_fun fun J_3 r_1 x_2 a => plot_fun fun J_4 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_4) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_4)
    (legal_auto V J_4)) (Plot.app (l J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_4) ‹Plot x_3›) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))) (Plot.app
    (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))))))) (Plot.app (l J_4) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_4) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) U) J_4) (Plot.app (legal_ieval_const c J_4) (Plot.app (Plot.asLegal ‹Plot x_2› J_4) (Plot.app
    (legal_ieval_const r_2 J_4) (plot_id J_4))))) ‹Plot x_3›))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2)
    (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push
      ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_4) (Plot.app (Plot.asLegal ‹Plot x› J_4) (Plot.app
      (legal_ieval_const r J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app (legal_ieval_const r_2 J_4) (plot_id J_4)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_4) (Plot.app (legal_ieval_const r_1 J_4) (Plot.app
      (legal_ieval_const r_2 J_4) (plot_id J_4))))))))))) _]

include l

set_option maxHeartbeats 4000000 in
theorem cost : 4 * edge (move p c) F = sky F c + swap F + 2 * turn F p := by
  unfold edge swap turn gap
  rw [sky_eq F c l,ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tile U I) J_1)) (plot_proof fun i => testable_prod U (I ×ᵢ I))) (plot_proof
                                         fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2)
    (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_1›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) J_2) (Plot.app (legal_ieval_const (move p c) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2)
    (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))) ‹Plot x_1›)))))) _]
  (suffices q0 : ∀ (i : NSA.Obj.El J), (4 * ravg fun j => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move p c) (ipair i j)) i_1)) ^ 2) = ((ravg fun u => ravg fun i_1 => ravg fun j => Flag.d (F (point u i_1 j)) (F (point
     (HEquiv.eval (ieval c i) u) i_1 j)) ^ 2) + ravg fun u => ravg fun i => ravg fun i_1 => Flag.d ((fun j => F (point u j i)) i_1) ((fun j => F (point u i j)) i_1) ^ 2) + 2 * ravg fun u => ravg fun i => ravg fun j => Flag.d (F
     (point u i j)) (F (point u i (HEquiv.eval (ieval p u) j))) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 qi5 qi6
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      have q8 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
      have q9 := @testable_prod _ _ (@Scale.instTestableOfSmallBot _ q8) (@Scale.instTestableOfSmallBot _ q8)
      have q15 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
      have q24 := @testable_prod _ _ qi1 (@testable_prod _ _ qi3 qi3)
      have q31 := @instNonemptyElProdObj _ _ qi2 (@instNonemptyElProdObj _ _ qi4 qi4)
      have q43 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q60 := Space.witness q4
      have q63 := @instHFiniteOfTestable _ q24
      have q65 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El J) (q3 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (ProdObj Bit Bit) q1 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q6) (fun (q7 : NSA.Obj.El q1.obj) => q9) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => q9)) :); have q12 := (fun (q11 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ q9 :);
        have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12 (plot_proof q12) :); have q16 := (fun (q14 : NSA.Obj.El q1.obj) => @instNonemptyElProdObj _ _ q15 q15 :); have q17 := (@Plot.app _ _ _ _ _ _ _ _ q13 q16 (plot_proof q16) :);
        have q62 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q1.obj)) (q20 : NSA.Obj.El q18.obj → NSA.Obj.El (ProdObj Bit Bit)) (q21 : Plot q20) => have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl q5) (Tile U I) q18 :);
        have q25 := (plot_proof (fun (q23 : NSA.Obj.El q18.obj) => q24) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q18) q22) (fun (q23 : NSA.Obj.El q18.obj) => q24) q25 :); have q28 := (fun
        (q27 : NSA.Obj.El q18.obj) => @instHFiniteOfTestable _ q24 :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q26 q28 (plot_proof q28) :); have q32 := (plot_proof (fun (q30 : NSA.Obj.El q18.obj) => q31) :);
        have q33 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q18.obj) => q31) q32 :); have q59 := (fun (q34 : Probe) (q35 : NSA.Obj.El (Arr q34.obj q18.obj)) (q36 : NSA.Obj.El q34.obj → NSA.Obj.El (Tile U I))
        (q37 : Plot q36) => have q38 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q34 :); have q39 := (Plot.app (Plot.app (@Flag.legal_d G kx C q34) q38) (Plot.app (l q34) q37) :); have q42 := (fun (q40 : NSA.Obj.El q34.obj) =>
        @HEquiv.eval._proof_1 (Tile U I) (Tile U I) (ieval (move p c) (ipair (q2 (ieval q19 (ieval q35 q40))) (q20 (ieval q35 q40)))) (q36 q40) :); have q44 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
        Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty (Tile U I)) (Tile U I)) q34 :); have q45 := (@legal_ieval_const (Key J) (HPerm (Tile U I)) (move p c) q34 :); have q48 := (fun
        (q46 : NSA.Obj.El q34.obj) => @ipair._proof_1 J (ProdObj Bit Bit) (q2 (ieval q19 (ieval q35 q46))) (q20 (ieval q35 q46)) :); have q49 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty J) (ProdObj Bit Bit)) q34 :); have q50 := (Plot.app (@legal_ieval_const q34.obj q18.obj q35 q34) (plot_id q34) :); have q51 := (Plot.app
        (@legal_ieval_const q18.obj q1.obj q19 q34) q50 :); have q52 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q49 (Plot.app (Plot.asLegal q3 q34) q51) :); have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q52 (Plot.app
        (Plot.asLegal q21 q34) q50) :); have q54 := (@Plot.app _ _ _ _ _ _ _ _ q45 (fun i => ipair (q2 (ieval q19 (ieval q35 i))) (q20 (ieval q35 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q53) :); have q55 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2 ≃ ρ.2) q44 q54 :); have q56 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q55 q37 :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ (l q34) (fun i => HEquiv.eval (ieval (move p c) (ipair (q2 (ieval q19 (ieval q35 i)))
        (q20 (ieval q35 i)))) (q36 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q56) :); (Plot.app (@Scale.legal_pow G 2 q34) (Plot.app q39 q57) :) :); have q61 := (@plot_fun q18 (fun i => NSA.Obj.El (Tile U I)) (fun i x =>
        Scale.R G) q4 q60 (fun i => instLawElInternalSpaceDyn (Tile U I)) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move p c) (ipair (q2 (ieval q19 i))
        (q20 i))) i_1)) ^ 2) q59 :); (Plot.app q33 q61 :) :); have q64 := (@plot_fun q1 (fun i => NSA.Obj.El (ProdObj Bit Bit)) (fun i x => Scale.R G) q4 q60 (fun i => instLawElInternalSpaceDyn (ProdObj Bit Bit)) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move p c) (ipair (q2 i) j)) i_1)) ^ 2) q62 :); (Plot.app q17 q64 :)
      have q66 := @instHFiniteOfTestable _ q9
      have q67 := @instNonemptyElProdObj _ _ q15 q15
      have q68 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q60 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval
        (move p c) (ipair i j)) i_1)) ^ 2) q65
      have q69 := @instHFiniteOfTestable _ qi5
      let q70 := HDist.measure (HDist.unif J)
      have q71 := @HMeasure.slim_of_testable _ q70 qi5
      have q72 := @instModMassMeasure J G (HDist.unif J)
      have q73 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q70) (fun i => ravg fun j => ravg fun i_1 => Flag.d (F i_1) (F (HEquiv.eval (ieval (move p c) (ipair i j)) i_1)) ^ 2) q68
      have q74 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q155 := @instHFiniteOfTestable _ qi3
      have q159 := fun (q75 : Probe) (q76 : NSA.Obj.El q75.obj → NSA.Obj.El J) (q77 : Plot q76) => have q78 := (Plot.app (@legal_ravg.{0} G q75) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) U q75) :); have q80 := (plot_proof (fun
        (q79 : NSA.Obj.El q75.obj) => qi1) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ q78 (fun (q79 : NSA.Obj.El q75.obj) => qi1) q80 :); have q83 := (fun (q82 : NSA.Obj.El q75.obj) => @instHFiniteOfTestable _ qi1 :);
        have q84 := (@Plot.app _ _ _ _ _ _ _ _ q81 q83 (plot_proof q83) :); have q86 := (plot_proof (fun (q85 : NSA.Obj.El q75.obj) => qi2) :); have q87 := (@Plot.app _ _ _ _ _ _ _ _ q84 (fun (q85 : NSA.Obj.El q75.obj) => qi2) q86 :);
        have q157 := (fun (q88 : Probe) (q89 : NSA.Obj.El (Arr q88.obj q75.obj)) (q90 : NSA.Obj.El q88.obj → NSA.Obj.El U) (q91 : Plot q90) => have q92 := (Plot.app (@legal_ravg.{0} G q88) (@legal_auto _ _ _
        (NSA.instAllLegalEl q5) I q88) :); have q94 := (plot_proof (fun (q93 : NSA.Obj.El q88.obj) => qi3) :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ q92 (fun (q93 : NSA.Obj.El q88.obj) => qi3) q94 :); have q97 := (fun
        (q96 : NSA.Obj.El q88.obj) => @instHFiniteOfTestable _ qi3 :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q95 q97 (plot_proof q97) :); have q100 := (plot_proof (fun (q99 : NSA.Obj.El q88.obj) => qi4) :);
        have q101 := (@Plot.app _ _ _ _ _ _ _ _ q98 (fun (q99 : NSA.Obj.El q88.obj) => qi4) q100 :); have q154 := (fun (q102 : Probe) (q103 : NSA.Obj.El (Arr q102.obj q88.obj)) (q104 : NSA.Obj.El q102.obj → NSA.Obj.El I)
        (q105 : Plot q104) => have q106 := (Plot.app (@legal_ravg.{0} G q102) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q102) :); have q108 := (plot_proof (fun (q107 : NSA.Obj.El q102.obj) => qi3) :);
        have q109 := (@Plot.app _ _ _ _ _ _ _ _ q106 (fun (q107 : NSA.Obj.El q102.obj) => qi3) q108 :); have q111 := (fun (q110 : NSA.Obj.El q102.obj) => @instHFiniteOfTestable _ qi3 :); have q112 := (@Plot.app _ _ _ _ _ _ _ _ q109 q111
        (plot_proof q111) :); have q114 := (plot_proof (fun (q113 : NSA.Obj.El q102.obj) => qi4) :); have q115 := (@Plot.app _ _ _ _ _ _ _ _ q112 (fun (q113 : NSA.Obj.El q102.obj) => qi4) q114 :); have q152 := (fun (q116 : Probe)
        (q117 : NSA.Obj.El (Arr q116.obj q102.obj)) (q118 : NSA.Obj.El q116.obj → NSA.Obj.El I) (q119 : Plot q118) => have q120 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q116 :); have q123 := (fun (q121 : NSA.Obj.El q116.obj) =>
        @ipair._proof_1 U (ProdObj I I) (q90 (ieval q103 (ieval q117 q121))) (ipair (q104 (ieval q117 q121)) (q118 q121)) :); have q124 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) (ProdObj I I)) q116 :); have q125 := (Plot.app (@legal_ieval_const q116.obj q102.obj q117 q116) (plot_id q116) :); have q126 := (Plot.app
        (@legal_ieval_const q102.obj q88.obj q103 q116) q125 :); have q127 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q124 (Plot.app (Plot.asLegal q91 q116) q126) :); have q130 := (fun (q128 : NSA.Obj.El q116.obj) => @ipair._proof_1 I I
        (q104 (ieval q117 q128)) (q118 q128) :); have q131 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) I) q116 :);
        have q132 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q131 (Plot.app (Plot.asLegal q105 q116) q125) :); have q133 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q132 q119 :); have q134 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
        ρ.1.2) _ _ (fun i => ipair (q104 (ieval q117 i)) (q118 i)) q127 (@Transfer.Prog.plot_read _ _ _ _ _ _ q130 q133) :); have q135 := (@Plot.app _ _ _ _ _ _ _ _ (l q116) (fun i => point (q90 (ieval q103 (ieval q117 i))) (q104
        (ieval q117 i)) (q118 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q123 q134) :); have q136 := (Plot.app (Plot.app (@Flag.legal_d G kx C q116) q120) q135 :); have q139 := (fun (q137 : NSA.Obj.El q116.obj) => @ipair._proof_1 U
        (ProdObj I I) (HEquiv.eval (ieval c (q76 (ieval q89 (ieval q103 (ieval q117 q137))))) (q90 (ieval q103 (ieval q117 q137)))) (ipair (q104 (ieval q117 q137)) (q118 q137)) :); have q142 := (fun (q140 : NSA.Obj.El q116.obj) =>
        @HEquiv.eval._proof_1 U U (ieval c (q76 (ieval q89 (ieval q103 (ieval q117 q140))))) (q90 (ieval q103 (ieval q117 q140))) :); have q143 := (@legal_auto _ _ _ q43 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) U) q116 :); have q144 := (Plot.app (@legal_ieval_const q88.obj q75.obj q89 q116) q126 :); have q145 := (Plot.app (@legal_ieval_const J (HPerm U) c q116)
        (Plot.app (Plot.asLegal q77 q116) q144) :); have q146 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q143 q145 :); have q147 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q146 (Plot.app (Plot.asLegal q91 q116) q126) :);
        have q148 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval c (q76 (ieval q89 (ieval q103 (ieval q117 i))))) (q90 (ieval q103 (ieval q117 i)))) q124
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q142 q147) :); have q149 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q104 (ieval q117 i)) (q118 i)) q148 (@Transfer.Prog.plot_read _ _ _ _ _ _ q130 q133) :);
        have q150 := (@Plot.app _ _ _ _ _ _ _ _ (l q116) (fun i => point (HEquiv.eval (ieval c (q76 (ieval q89 (ieval q103 (ieval q117 i))))) (q90 (ieval q103 (ieval q117 i)))) (q104 (ieval q117 i)) (q118 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q149) :); (Plot.app (@Scale.legal_pow G 2 q116) (Plot.app q136 q150) :) :); have q153 := (@plot_fun q102 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q60 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q90 (ieval q103 i)) (q104 i) j)) (F (point (HEquiv.eval (ieval c (q76 (ieval q89 (ieval q103 i)))) (q90 (ieval q103 i)))
        (q104 i) j)) ^ 2) q152 :); (Plot.app q115 q153 :) :); have q156 := (@plot_fun q88 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q60 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i i_1 => ravg fun j => Flag.d (F (point (q90 i) i_1 j)) (F (point (HEquiv.eval (ieval c (q76 (ieval q89 i))) (q90 i)) i_1 j)) ^ 2) q154 :); (Plot.app q101 q156 :) :); have q158 := (@plot_fun q75 (fun i => NSA.Obj.El U)
        (fun i x => Scale.R G) q4 q60 (fun i => instLawElInternalSpaceDyn U) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i u => ravg fun i_1 => ravg fun j => Flag.d (F (point u i_1 j)) (F (point (HEquiv.eval (ieval c
        (q76 i)) u) i_1 j)) ^ 2) q157 :); (Plot.app q87 q158 :)
      have q160 := @instHFiniteOfTestable _ qi1
      have q161 := @legal_fun (NSA.Obj.El J) (fun x => Scale.R G) q4 q60 (instLawElInternalSpaceDyn J) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun u => ravg fun i_1 => ravg fun j => Flag.d (F (point u i_1 j)) (F
        (point (HEquiv.eval (ieval c i) u) i_1 j)) ^ 2) q159
      have q162 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El J) ravg (instSummatorRElReval q70) (fun i => ravg fun u => ravg fun i_1 => ravg fun j => Flag.d (F (point u i_1 j)) (F (point (HEquiv.eval
        (ieval c i) u) i_1 j)) ^ 2) q161
      have q163 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q71) (ravg fun u => ravg fun i => ravg fun i_1 => Flag.d (F (point u i_1 i)) (F (point u i i_1)) ^ 2) rfl
      have q164 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q165 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q71) (2 * ravg fun u => ravg fun i => ravg fun j => Flag.d (F (point u i j)) (F (point u i (HEquiv.eval (ieval p u) j))) ^ 2) rfl
      have q166 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q71 q72 _ (@instSupportSupp J q70)
      have q167 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 q73) (Sums.add _ (Sums.add _ q162 q163) q165) True.intro q0)); intro s
  rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tile U I) J_1)) (plot_proof fun i => testable_prod U (I ×ᵢ I))) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app
    (l J_2) ‹Plot x_1›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) J_2) (Plot.app (legal_ieval_const (move p c) J_2) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty J) (Bit ×ᵢ Bit)) s) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))))) ‹Plot x_1›)))))) _,ravg_bit
    (h := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto Bit J_1)) (plot_proof fun i => Scale.instTestableOfSmallBot Bit)) (plot_proof fun i =>
               instHFiniteOfTestable)) (plot_proof fun i => instNonemptyHy Bool)) (plot_fun fun J_2 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto (Tile U I) J_2)) (plot_proof fun i =>
    testable_prod U (I ×ᵢ I))) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_3 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_3)
    (legal_auto V J_3)) (Plot.app (l J_3) ‹Plot x_2›)) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
    Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I))
    (Tile U I)) J_3) (Plot.app (legal_ieval_const (move p c) J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Bit ×ᵢ Bit)) s) J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (plot_id J_3))))))))) ‹Plot x_2›))))))) _,ravg_bit (h := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tile U I) J_1)) (plot_proof fun i => testable_prod U (I ×ᵢ I))) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_1›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) J_2) (Plot.app (legal_ieval_const (move p c) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Bit ×ᵢ Bit)) s) J_2)
    (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
      ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) (std false)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2)
      (plot_id J_2))))))))) ‹Plot x_1›)))))) _,ravg_bit (h := by exact fun I_1 => plot_fun fun J_1 r x a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto (Tile U I) J_1)) (plot_proof fun i => testable_prod U (I ×ᵢ I))) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => instNonemptyElProdObj)) (plot_fun fun J_2 r x_1 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) ‹Plot x_1›)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) J_2) (Plot.app (legal_ieval_const (move p c) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty J) (Bit ×ᵢ Bit)) s) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) Bit (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Bit) Bit) (std true)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (plot_id J_2))))))))) ‹Plot x_1›)))))) _]
  have trip (g : HPerm (Tile U I)) :
      ravg (fun z => (F z).d (F (g z)) ^ 2) =
        ravg fun u => ravg fun i => ravg fun j =>
          (F (point u i j)).d (F (g (point u i j))) ^ 2 := by
    rw [ravg_pair (hf := by exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) ‹Plot x›)) (Plot.app (l J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tile U I) (Tile U I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) g) J) ‹Plot x›))))) _]; congr; funext; rw [ravg_pair
      (hf := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7; exact fun I_1 => plot_fun fun J r x a => Plot.app (Scale.legal_pow 2 J) (Plot.app (Plot.app (Plot.app (Flag.legal_d J) (legal_auto V J)) (Plot.app (l J) (Transfer.Prog.plot_read
      ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) p4_7) J) ‹Plot x›)))) (Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ =>
      ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv (Tile U I)
      (Tile U I)) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (Tile U I)) (Tile U I)) g) J)
      (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ =>
      ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) p4_7) J) ‹Plot x›))))))) _]; rfl
  rw [trip, trip, trip, trip]
  (suffices q0 : ∀ (i : NSA.Obj.El U), 4 * ((((ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std false)))) (point i i_1 j))) ^ 2) + ravg fun i_1 => ravg fun j =>
     Flag.d (F (point i i_1 j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std true)))) (point i i_1 j))) ^ 2) / 2 + ((ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval (ieval (move p c) (ipair s
     (ipair (std true) (std false)))) (point i i_1 j))) ^ 2) + ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std true) (std true)))) (point i i_1 j))) ^ 2) / 2) / 2) = ((ravg
     fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point (HEquiv.eval (ieval c s) i) i_1 j)) ^ 2) + ravg fun i_1 => ravg fun i_2 => Flag.d ((fun j => F (point i j i_1)) i_2) ((fun j => F (point i i_1 j)) i_2) ^ 2) + 2 * ravg
     fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4 _ _
      let q4 : (Space.{1}) := internalSpace Dyn
      let q5 := GermKit.U.standard Type
      let q35 := ProdObj I I
      have q38 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) q35
      let q46 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty I) I
      let q53 := Tile U I
      let q54 := ieval (move p c) (ipair s (ipair (std false) (std false)))
      have q57 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q58 := HEquiv q53 q53
      let q59 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty q53) q53
      let q65 := Space.witness q4
      have q68 := @instHFiniteOfTestable _ qi3
      have q70 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q6 := (Plot.app (@legal_ravg.{0} G q1) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q1) :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ q6 (fun
        (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi3)) :); have q10 := (fun (q9 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (@Plot.app _ _ _ _ _ _ _ _ q8 q10 (plot_proof q10) :);
        have q13 := (plot_proof (fun (q12 : NSA.Obj.El q1.obj) => qi4) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q1.obj) => qi4) q13 :); have q67 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q1.obj))
        (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (Plot.app (@legal_ravg.{0} G q15) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q15) :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q15.obj) => qi3) :);
        have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q15.obj) => qi3) q21 :); have q24 := (fun (q23 : NSA.Obj.El q15.obj) => @instHFiniteOfTestable _ qi3 :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 q24
        (plot_proof q24) :); have q27 := (plot_proof (fun (q26 : NSA.Obj.El q15.obj) => qi4) :); have q28 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun (q26 : NSA.Obj.El q15.obj) => qi4) q27 :); have q64 := (fun (q29 : Probe) (q30 : NSA.Obj.El
        (Arr q29.obj q15.obj)) (q31 : NSA.Obj.El q29.obj → NSA.Obj.El I) (q32 : Plot q31) => have q33 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q29 :); have q37 := (fun (q34 : NSA.Obj.El q29.obj) => @ipair._proof_1 U q35 (q2
        (ieval q16 (ieval q30 q34))) (ipair (q17 (ieval q30 q34)) (q31 q34)) :); have q40 := (Plot.app (@legal_ieval_const q29.obj q15.obj q30 q29) (plot_id q29) :); have q41 := (Plot.app (@legal_ieval_const q15.obj q1.obj q16 q29) q40 :);
        have q42 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q29) (Plot.app (Plot.asLegal q3 q29) q41) :); have q45 := (fun (q43 : NSA.Obj.El q29.obj) => @ipair._proof_1 I I (q17 (ieval q30 q43)) (q31 q43) :);
        have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q29) (Plot.app (Plot.asLegal q18 q29) q40) :); have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q47 q32 :);
        have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q17 (ieval q30 i)) (q31 i)) q42 (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (l q29) (fun i => point (q2
        (ieval q16 (ieval q30 i))) (q17 (ieval q30 i)) (q31 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q49) :); have q51 := (Plot.app (Plot.app (@Flag.legal_d G kx C q29) q33) q50 :); have q56 := (fun (q52 : NSA.Obj.El q29.obj) =>
        @HEquiv.eval._proof_1 q53 q53 q54 (point (q2 (ieval q16 (ieval q30 q52))) (q17 (ieval q30 q52)) (q31 q52)) :); have q60 := (@legal_auto _ _ _ q57 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
        ρ.1.2 ≃ ρ.2) q58 q59 q54) q29 :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point (q2 (ieval q16 (ieval q30 i))) (q17 (ieval q30 i)) (q31 i)) q60 (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q49) :);
        have q62 := (@Plot.app _ _ _ _ _ _ _ _ (l q29) (fun i => HEquiv.eval q54 (point (q2 (ieval q16 (ieval q30 i))) (q17 (ieval q30 i)) (q31 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q61) :); (Plot.app (@Scale.legal_pow G 2 q29)
        (Plot.app q51 q62) :) :); have q66 := (@plot_fun q15 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q2
        (ieval q16 i)) (q17 i) j)) (F (HEquiv.eval q54 (point (q2 (ieval q16 i)) (q17 i) j))) ^ 2) q64 :); (Plot.app q28 q66 :) :); have q69 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q2 i) i_1 j)) (F (HEquiv.eval q54 (point (q2 i) i_1 j))) ^ 2) q67 :); (Plot.app q14 q69 :)
      have q71 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval q54
        (point i i_1 j))) ^ 2) q70
      have q72 := @instHFiniteOfTestable _ qi1
      let q73 := HDist.measure (HDist.unif U)
      have q74 := @HMeasure.slim_of_testable _ q73 qi1
      have q75 := @instModMassMeasure U G (HDist.unif U)
      have q76 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval q54 (point i i_1 j))) ^ 2) q71
      let q124 := ieval (move p c) (ipair s (ipair (std false) (std true)))
      have q135 := fun (q77 : Probe) (q78 : NSA.Obj.El q77.obj → NSA.Obj.El U) (q79 : Plot q78) => have q80 := (Plot.app (@legal_ravg.{0} G q77) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q77) :); have q82 := (plot_proof (fun
        (q81 : NSA.Obj.El q77.obj) => qi3) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ q80 (fun (q81 : NSA.Obj.El q77.obj) => qi3) q82 :); have q85 := (plot_proof (fun (q84 : NSA.Obj.El q77.obj) => q68) :);
        have q86 := (@Plot.app _ _ _ _ _ _ _ _ q83 (fun (q84 : NSA.Obj.El q77.obj) => q68) q85 :); have q88 := (plot_proof (fun (q87 : NSA.Obj.El q77.obj) => qi4) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _ q86 (fun
        (q87 : NSA.Obj.El q77.obj) => qi4) q88 :); have q133 := (fun (q90 : Probe) (q91 : NSA.Obj.El (Arr q90.obj q77.obj)) (q92 : NSA.Obj.El q90.obj → NSA.Obj.El I) (q93 : Plot q92) => have q94 := (Plot.app (@legal_ravg.{0} G q90)
        (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q90) :); have q96 := (plot_proof (fun (q95 : NSA.Obj.El q90.obj) => qi3) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ q94 (fun (q95 : NSA.Obj.El q90.obj) => qi3) q96 :);
        have q99 := (plot_proof (fun (q98 : NSA.Obj.El q90.obj) => q68) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 (fun (q98 : NSA.Obj.El q90.obj) => q68) q99 :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q90.obj) => qi4) :);
        have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q90.obj) => qi4) q102 :); have q131 := (fun (q104 : Probe) (q105 : NSA.Obj.El (Arr q104.obj q90.obj)) (q106 : NSA.Obj.El q104.obj → NSA.Obj.El I)
        (q107 : Plot q106) => have q108 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q104 :); have q111 := (fun (q109 : NSA.Obj.El q104.obj) => @ipair._proof_1 U q35 (q78 (ieval q91 (ieval q105 q109))) (ipair (q92 (ieval q105 q109))
        (q106 q109)) :); have q112 := (Plot.app (@legal_ieval_const q104.obj q90.obj q105 q104) (plot_id q104) :); have q113 := (Plot.app (@legal_ieval_const q90.obj q77.obj q91 q104) q112 :); have q114 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q104) (Plot.app (Plot.asLegal q79 q104) q113) :); have q117 := (fun (q115 : NSA.Obj.El q104.obj) => @ipair._proof_1 I I (q92 (ieval q105 q115)) (q106 q115) :);
        have q118 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q104) (Plot.app (Plot.asLegal q93 q104) q112) :); have q119 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q118 q107 :);
        have q120 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q92 (ieval q105 i)) (q106 i)) q114 (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q119) :); have q121 := (@Plot.app _ _ _ _ _ _ _ _ (l q104) (fun i =>
        point (q78 (ieval q91 (ieval q105 i))) (q92 (ieval q105 i)) (q106 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q120) :); have q122 := (Plot.app (Plot.app (@Flag.legal_d G kx C q104) q108) q121 :); have q126 := (fun
        (q123 : NSA.Obj.El q104.obj) => @HEquiv.eval._proof_1 q53 q53 q124 (point (q78 (ieval q91 (ieval q105 q123))) (q92 (ieval q105 q123)) (q106 q123)) :); have q127 := (@legal_auto _ _ _ q57 (Transfer.Prog.push
        ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q58 q59 q124) q104 :); have q128 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point (q78 (ieval q91 (ieval q105 i))) (q92 (ieval q105 i))
        (q106 i)) q127 (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q120) :); have q129 := (@Plot.app _ _ _ _ _ _ _ _ (l q104) (fun i => HEquiv.eval q124 (point (q78 (ieval q91 (ieval q105 i))) (q92 (ieval q105 i)) (q106 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q126 q128) :); (Plot.app (@Scale.legal_pow G 2 q104) (Plot.app q122 q129) :) :); have q132 := (@plot_fun q90 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q78 (ieval q91 i)) (q92 i) j)) (F (HEquiv.eval q124 (point (q78 (ieval q91 i)) (q92 i) j))) ^ 2) q131 :);
        (Plot.app q103 q132 :) :); have q134 := (@plot_fun q77 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j =>
        Flag.d (F (point (q78 i) i_1 j)) (F (HEquiv.eval q124 (point (q78 i) i_1 j))) ^ 2) q133 :); (Plot.app q89 q134 :)
      have q136 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F
        (HEquiv.eval q124 (point i i_1 j))) ^ 2) q135
      have q137 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval q124 (point i i_1 j))) ^ 2) q136
      have q138 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q186 := ieval (move p c) (ipair s (ipair (std true) (std false)))
      have q197 := fun (q139 : Probe) (q140 : NSA.Obj.El q139.obj → NSA.Obj.El U) (q141 : Plot q140) => have q142 := (Plot.app (@legal_ravg.{0} G q139) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q139) :); have q144 := (plot_proof (fun
        (q143 : NSA.Obj.El q139.obj) => qi3) :); have q145 := (@Plot.app _ _ _ _ _ _ _ _ q142 (fun (q143 : NSA.Obj.El q139.obj) => qi3) q144 :); have q147 := (plot_proof (fun (q146 : NSA.Obj.El q139.obj) => q68) :);
        have q148 := (@Plot.app _ _ _ _ _ _ _ _ q145 (fun (q146 : NSA.Obj.El q139.obj) => q68) q147 :); have q150 := (plot_proof (fun (q149 : NSA.Obj.El q139.obj) => qi4) :); have q151 := (@Plot.app _ _ _ _ _ _ _ _ q148 (fun
        (q149 : NSA.Obj.El q139.obj) => qi4) q150 :); have q195 := (fun (q152 : Probe) (q153 : NSA.Obj.El (Arr q152.obj q139.obj)) (q154 : NSA.Obj.El q152.obj → NSA.Obj.El I) (q155 : Plot q154) => have q156 := (Plot.app
        (@legal_ravg.{0} G q152) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q152) :); have q158 := (plot_proof (fun (q157 : NSA.Obj.El q152.obj) => qi3) :); have q159 := (@Plot.app _ _ _ _ _ _ _ _ q156 (fun (q157 : NSA.Obj.El q152.obj) =>
        qi3) q158 :); have q161 := (plot_proof (fun (q160 : NSA.Obj.El q152.obj) => q68) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ q159 (fun (q160 : NSA.Obj.El q152.obj) => q68) q161 :); have q164 := (plot_proof (fun
        (q163 : NSA.Obj.El q152.obj) => qi4) :); have q165 := (@Plot.app _ _ _ _ _ _ _ _ q162 (fun (q163 : NSA.Obj.El q152.obj) => qi4) q164 :); have q193 := (fun (q166 : Probe) (q167 : NSA.Obj.El (Arr q166.obj q152.obj))
        (q168 : NSA.Obj.El q166.obj → NSA.Obj.El I) (q169 : Plot q168) => have q170 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q166 :); have q173 := (fun (q171 : NSA.Obj.El q166.obj) => @ipair._proof_1 U q35 (q140 (ieval q153
        (ieval q167 q171))) (ipair (q154 (ieval q167 q171)) (q168 q171)) :); have q174 := (Plot.app (@legal_ieval_const q166.obj q152.obj q167 q166) (plot_id q166) :); have q175 := (Plot.app
        (@legal_ieval_const q152.obj q139.obj q153 q166) q174 :); have q176 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q166) (Plot.app (Plot.asLegal q141 q166) q175) :); have q179 := (fun
        (q177 : NSA.Obj.El q166.obj) => @ipair._proof_1 I I (q154 (ieval q167 q177)) (q168 q177) :); have q180 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q166) (Plot.app (Plot.asLegal q155 q166) q174) :);
        have q181 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q180 q169 :); have q182 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q154 (ieval q167 i)) (q168 i)) q176
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q179 q181) :); have q183 := (@Plot.app _ _ _ _ _ _ _ _ (l q166) (fun i => point (q140 (ieval q153 (ieval q167 i))) (q154 (ieval q167 i)) (q168 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q182) :); have q184 := (Plot.app (Plot.app (@Flag.legal_d G kx C q166) q170) q183 :); have q188 := (fun (q185 : NSA.Obj.El q166.obj) => @HEquiv.eval._proof_1 q53 q53 q186 (point (q140
        (ieval q153 (ieval q167 q185))) (q154 (ieval q167 q185)) (q168 q185)) :); have q189 := (@legal_auto _ _ _ q57 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q58 q59 q186) q166 :);
        have q190 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point (q140 (ieval q153 (ieval q167 i))) (q154 (ieval q167 i)) (q168 i)) q189 (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q182) :);
        have q191 := (@Plot.app _ _ _ _ _ _ _ _ (l q166) (fun i => HEquiv.eval q186 (point (q140 (ieval q153 (ieval q167 i))) (q154 (ieval q167 i)) (q168 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q188 q190) :); (Plot.app
        (@Scale.legal_pow G 2 q166) (Plot.app q184 q191) :) :); have q194 := (@plot_fun q152 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i j => Flag.d (F (point (q140 (ieval q153 i)) (q154 i) j)) (F (HEquiv.eval q186 (point (q140 (ieval q153 i)) (q154 i) j))) ^ 2) q193 :); (Plot.app q165 q194 :) :); have q196 := (@plot_fun q139 (fun i => NSA.Obj.El I)
        (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q140 i) i_1 j)) (F (HEquiv.eval q186 (point
        (q140 i) i_1 j))) ^ 2) q195 :); (Plot.app q151 q196 :)
      have q198 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F
        (HEquiv.eval q186 (point i i_1 j))) ^ 2) q197
      have q199 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval q186 (point i i_1 j))) ^ 2) q198
      let q247 := ieval (move p c) (ipair s (ipair (std true) (std true)))
      have q258 := fun (q200 : Probe) (q201 : NSA.Obj.El q200.obj → NSA.Obj.El U) (q202 : Plot q201) => have q203 := (Plot.app (@legal_ravg.{0} G q200) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q200) :); have q205 := (plot_proof (fun
        (q204 : NSA.Obj.El q200.obj) => qi3) :); have q206 := (@Plot.app _ _ _ _ _ _ _ _ q203 (fun (q204 : NSA.Obj.El q200.obj) => qi3) q205 :); have q208 := (plot_proof (fun (q207 : NSA.Obj.El q200.obj) => q68) :);
        have q209 := (@Plot.app _ _ _ _ _ _ _ _ q206 (fun (q207 : NSA.Obj.El q200.obj) => q68) q208 :); have q211 := (plot_proof (fun (q210 : NSA.Obj.El q200.obj) => qi4) :); have q212 := (@Plot.app _ _ _ _ _ _ _ _ q209 (fun
        (q210 : NSA.Obj.El q200.obj) => qi4) q211 :); have q256 := (fun (q213 : Probe) (q214 : NSA.Obj.El (Arr q213.obj q200.obj)) (q215 : NSA.Obj.El q213.obj → NSA.Obj.El I) (q216 : Plot q215) => have q217 := (Plot.app
        (@legal_ravg.{0} G q213) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q213) :); have q219 := (plot_proof (fun (q218 : NSA.Obj.El q213.obj) => qi3) :); have q220 := (@Plot.app _ _ _ _ _ _ _ _ q217 (fun (q218 : NSA.Obj.El q213.obj) =>
        qi3) q219 :); have q222 := (plot_proof (fun (q221 : NSA.Obj.El q213.obj) => q68) :); have q223 := (@Plot.app _ _ _ _ _ _ _ _ q220 (fun (q221 : NSA.Obj.El q213.obj) => q68) q222 :); have q225 := (plot_proof (fun
        (q224 : NSA.Obj.El q213.obj) => qi4) :); have q226 := (@Plot.app _ _ _ _ _ _ _ _ q223 (fun (q224 : NSA.Obj.El q213.obj) => qi4) q225 :); have q254 := (fun (q227 : Probe) (q228 : NSA.Obj.El (Arr q227.obj q213.obj))
        (q229 : NSA.Obj.El q227.obj → NSA.Obj.El I) (q230 : Plot q229) => have q231 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q227 :); have q234 := (fun (q232 : NSA.Obj.El q227.obj) => @ipair._proof_1 U q35 (q201 (ieval q214
        (ieval q228 q232))) (ipair (q215 (ieval q228 q232)) (q229 q232)) :); have q235 := (Plot.app (@legal_ieval_const q227.obj q213.obj q228 q227) (plot_id q227) :); have q236 := (Plot.app
        (@legal_ieval_const q213.obj q200.obj q214 q227) q235 :); have q237 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q227) (Plot.app (Plot.asLegal q202 q227) q236) :); have q240 := (fun
        (q238 : NSA.Obj.El q227.obj) => @ipair._proof_1 I I (q215 (ieval q228 q238)) (q229 q238) :); have q241 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q227) (Plot.app (Plot.asLegal q216 q227) q235) :);
        have q242 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q241 q230 :); have q243 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q215 (ieval q228 i)) (q229 i)) q237
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q240 q242) :); have q244 := (@Plot.app _ _ _ _ _ _ _ _ (l q227) (fun i => point (q201 (ieval q214 (ieval q228 i))) (q215 (ieval q228 i)) (q229 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q234 q243) :); have q245 := (Plot.app (Plot.app (@Flag.legal_d G kx C q227) q231) q244 :); have q249 := (fun (q246 : NSA.Obj.El q227.obj) => @HEquiv.eval._proof_1 q53 q53 q247 (point (q201
        (ieval q214 (ieval q228 q246))) (q215 (ieval q228 q246)) (q229 q246)) :); have q250 := (@legal_auto _ _ _ q57 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q58 q59 q247) q227 :);
        have q251 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point (q201 (ieval q214 (ieval q228 i))) (q215 (ieval q228 i)) (q229 i)) q250 (@Transfer.Prog.plot_read _ _ _ _ _ _ q234 q243) :);
        have q252 := (@Plot.app _ _ _ _ _ _ _ _ (l q227) (fun i => HEquiv.eval q247 (point (q201 (ieval q214 (ieval q228 i))) (q215 (ieval q228 i)) (q229 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q249 q251) :); (Plot.app
        (@Scale.legal_pow G 2 q227) (Plot.app q245 q252) :) :); have q255 := (@plot_fun q213 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
        (fun i j => Flag.d (F (point (q201 (ieval q214 i)) (q215 i) j)) (F (HEquiv.eval q247 (point (q201 (ieval q214 i)) (q215 i) j))) ^ 2) q254 :); (Plot.app q226 q255 :) :); have q257 := (@plot_fun q200 (fun i => NSA.Obj.El I)
        (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q201 i) i_1 j)) (F (HEquiv.eval q247 (point
        (q201 i) i_1 j))) ^ 2) q256 :); (Plot.app q212 q257 :)
      have q259 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F
        (HEquiv.eval q247 (point i i_1 j))) ^ 2) q258
      have q260 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (HEquiv.eval q247 (point i i_1 j))) ^ 2) q259
      have q261 := Sums.add _ (Sums.div _ 2 (Sums.add _ q76 q137)) (Sums.div _ 2 (Sums.add _ q199 q260))
      have q262 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q325 := fun (q263 : Probe) (q264 : NSA.Obj.El q263.obj → NSA.Obj.El U) (q265 : Plot q264) => have q266 := (Plot.app (@legal_ravg.{0} G q263) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q263) :); have q268 := (plot_proof (fun
        (q267 : NSA.Obj.El q263.obj) => qi3) :); have q269 := (@Plot.app _ _ _ _ _ _ _ _ q266 (fun (q267 : NSA.Obj.El q263.obj) => qi3) q268 :); have q271 := (plot_proof (fun (q270 : NSA.Obj.El q263.obj) => q68) :);
        have q272 := (@Plot.app _ _ _ _ _ _ _ _ q269 (fun (q270 : NSA.Obj.El q263.obj) => q68) q271 :); have q274 := (plot_proof (fun (q273 : NSA.Obj.El q263.obj) => qi4) :); have q275 := (@Plot.app _ _ _ _ _ _ _ _ q272 (fun
        (q273 : NSA.Obj.El q263.obj) => qi4) q274 :); have q323 := (fun (q276 : Probe) (q277 : NSA.Obj.El (Arr q276.obj q263.obj)) (q278 : NSA.Obj.El q276.obj → NSA.Obj.El I) (q279 : Plot q278) => have q280 := (Plot.app
        (@legal_ravg.{0} G q276) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q276) :); have q282 := (plot_proof (fun (q281 : NSA.Obj.El q276.obj) => qi3) :); have q283 := (@Plot.app _ _ _ _ _ _ _ _ q280 (fun (q281 : NSA.Obj.El q276.obj) =>
        qi3) q282 :); have q285 := (plot_proof (fun (q284 : NSA.Obj.El q276.obj) => q68) :); have q286 := (@Plot.app _ _ _ _ _ _ _ _ q283 (fun (q284 : NSA.Obj.El q276.obj) => q68) q285 :); have q288 := (plot_proof (fun
        (q287 : NSA.Obj.El q276.obj) => qi4) :); have q289 := (@Plot.app _ _ _ _ _ _ _ _ q286 (fun (q287 : NSA.Obj.El q276.obj) => qi4) q288 :); have q321 := (fun (q290 : Probe) (q291 : NSA.Obj.El (Arr q290.obj q276.obj))
        (q292 : NSA.Obj.El q290.obj → NSA.Obj.El I) (q293 : Plot q292) => have q294 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q290 :); have q297 := (fun (q295 : NSA.Obj.El q290.obj) => @ipair._proof_1 U q35 (q264 (ieval q277
        (ieval q291 q295))) (ipair (q278 (ieval q291 q295)) (q292 q295)) :); have q298 := (Plot.app (@legal_ieval_const q290.obj q276.obj q291 q290) (plot_id q290) :); have q299 := (Plot.app
        (@legal_ieval_const q276.obj q263.obj q277 q290) q298 :); have q300 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q290) (Plot.app (Plot.asLegal q265 q290) q299) :); have q303 := (fun
        (q301 : NSA.Obj.El q290.obj) => @ipair._proof_1 I I (q278 (ieval q291 q301)) (q292 q301) :); have q304 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q290) (Plot.app (Plot.asLegal q279 q290) q298) :);
        have q305 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q304 q293 :); have q306 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q278 (ieval q291 i)) (q292 i)) q300
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q303 q305) :); have q307 := (@Plot.app _ _ _ _ _ _ _ _ (l q290) (fun i => point (q264 (ieval q277 (ieval q291 i))) (q278 (ieval q291 i)) (q292 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q297 q306) :); have q308 := (Plot.app (Plot.app (@Flag.legal_d G kx C q290) q294) q307 :); have q311 := (fun (q309 : NSA.Obj.El q290.obj) => @ipair._proof_1 U q35 (HEquiv.eval (ieval c s) (q264
        (ieval q277 (ieval q291 q309)))) (ipair (q278 (ieval q291 q309)) (q292 q309)) :); have q314 := (fun (q312 : NSA.Obj.El q290.obj) => @HEquiv.eval._proof_1 U U (ieval c s) (q264 (ieval q277 (ieval q291 q312))) :);
        have q315 := (@legal_auto _ _ _ q57 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv U U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q5
        (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q5 Transfer.Prog.empty U) U) (ieval c s)) q290 :); have q316 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q315 (Plot.app (Plot.asLegal q265 q290) q299) :);
        have q317 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval c s) (q264 (ieval q277 (ieval q291 i)))) (@legal_auto _ _ _ q38 q39 q290) (@Transfer.Prog.plot_read _ _ _ _ _ _ q314 q316) :);
        have q318 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q278 (ieval q291 i)) (q292 i)) q317 (@Transfer.Prog.plot_read _ _ _ _ _ _ q303 q305) :); have q319 := (@Plot.app _ _ _ _ _ _ _ _ (l q290) (fun i =>
        point (HEquiv.eval (ieval c s) (q264 (ieval q277 (ieval q291 i)))) (q278 (ieval q291 i)) (q292 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q311 q318) :); (Plot.app (@Scale.legal_pow G 2 q290) (Plot.app q308 q319) :) :);
        have q322 := (@plot_fun q276 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q264 (ieval q277 i))
        (q278 i) j)) (F (point (HEquiv.eval (ieval c s) (q264 (ieval q277 i))) (q278 i) j)) ^ 2) q321 :); (Plot.app q289 q322 :) :); have q324 := (@plot_fun q263 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q264 i) i_1 j)) (F (point (HEquiv.eval (ieval c s) (q264 i)) i_1 j)) ^ 2) q323 :);
        (Plot.app q275 q324 :)
      have q326 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point
        (HEquiv.eval (ieval c s) i) i_1 j)) ^ 2) q325
      have q327 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point (HEquiv.eval (ieval c s) i) i_1 j)) ^ 2) q326
      have q388 := fun (q328 : Probe) (q329 : NSA.Obj.El q328.obj → NSA.Obj.El U) (q330 : Plot q329) => have q331 := (Plot.app (@legal_ravg.{0} G q328) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q328) :); have q333 := (plot_proof (fun
        (q332 : NSA.Obj.El q328.obj) => qi3) :); have q334 := (@Plot.app _ _ _ _ _ _ _ _ q331 (fun (q332 : NSA.Obj.El q328.obj) => qi3) q333 :); have q336 := (plot_proof (fun (q335 : NSA.Obj.El q328.obj) => q68) :);
        have q337 := (@Plot.app _ _ _ _ _ _ _ _ q334 (fun (q335 : NSA.Obj.El q328.obj) => q68) q336 :); have q339 := (plot_proof (fun (q338 : NSA.Obj.El q328.obj) => qi4) :); have q340 := (@Plot.app _ _ _ _ _ _ _ _ q337 (fun
        (q338 : NSA.Obj.El q328.obj) => qi4) q339 :); have q386 := (fun (q341 : Probe) (q342 : NSA.Obj.El (Arr q341.obj q328.obj)) (q343 : NSA.Obj.El q341.obj → NSA.Obj.El I) (q344 : Plot q343) => have q345 := (Plot.app
        (@legal_ravg.{0} G q341) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q341) :); have q347 := (plot_proof (fun (q346 : NSA.Obj.El q341.obj) => qi3) :); have q348 := (@Plot.app _ _ _ _ _ _ _ _ q345 (fun (q346 : NSA.Obj.El q341.obj) =>
        qi3) q347 :); have q350 := (plot_proof (fun (q349 : NSA.Obj.El q341.obj) => q68) :); have q351 := (@Plot.app _ _ _ _ _ _ _ _ q348 (fun (q349 : NSA.Obj.El q341.obj) => q68) q350 :); have q353 := (plot_proof (fun
        (q352 : NSA.Obj.El q341.obj) => qi4) :); have q354 := (@Plot.app _ _ _ _ _ _ _ _ q351 (fun (q352 : NSA.Obj.El q341.obj) => qi4) q353 :); have q384 := (fun (q355 : Probe) (q356 : NSA.Obj.El (Arr q355.obj q341.obj))
        (q357 : NSA.Obj.El q355.obj → NSA.Obj.El I) (q358 : Plot q357) => have q359 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q355 :); have q362 := (fun (q360 : NSA.Obj.El q355.obj) => @ipair._proof_1 U q35 (q329 (ieval q342
        (ieval q356 q360))) (ipair (q357 q360) (q343 (ieval q356 q360))) :); have q363 := (Plot.app (@legal_ieval_const q355.obj q341.obj q356 q355) (plot_id q355) :); have q364 := (Plot.app
        (@legal_ieval_const q341.obj q328.obj q342 q355) q363 :); have q365 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q355) (Plot.app (Plot.asLegal q330 q355) q364) :); have q368 := (fun
        (q366 : NSA.Obj.El q355.obj) => @ipair._proof_1 I I (q357 q366) (q343 (ieval q356 q366)) :); have q369 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q355) q358 :); have q370 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2) q369 (Plot.app (Plot.asLegal q344 q355) q363) :); have q371 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q357 i) (q343 (ieval q356 i))) q365
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q368 q370) :); have q372 := (@Plot.app _ _ _ _ _ _ _ _ (l q355) (fun i => point (q329 (ieval q342 (ieval q356 i))) (q357 i) (q343 (ieval q356 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q362 q371) :); have q373 := (Plot.app (Plot.app (@Flag.legal_d G kx C q355) q359) q372 :); have q376 := (fun (q374 : NSA.Obj.El q355.obj) => @ipair._proof_1 U q35 (q329 (ieval q342
        (ieval q356 q374))) (ipair (q343 (ieval q356 q374)) (q357 q374)) :); have q379 := (fun (q377 : NSA.Obj.El q355.obj) => @ipair._proof_1 I I (q343 (ieval q356 q377)) (q357 q377) :);
        have q380 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q379 (@Transfer.Prog.plot_push q355 _ _ _ _ q357 (@Transfer.Prog.plot_push q355 _ _ _ _ _ (@legal_auto _ _ _ q38 q46 q355) (Plot.app (Plot.asLegal q344 q355) q363)) q358) :);
        have q381 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q343 (ieval q356 i)) (q357 i)) q365 q380 :); have q382 := (@Plot.app _ _ _ _ _ _ _ _ (l q355) (fun i => point (q329 (ieval q342 (ieval q356 i))) (q343
        (ieval q356 i)) (q357 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q376 q381) :); (Plot.app (@Scale.legal_pow G 2 q355) (Plot.app q373 q382) :) :); have q385 := (@plot_fun q341 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65
        (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (point (q329 (ieval q342 i)) i_1 (q343 i))) (F (point (q329 (ieval q342 i)) (q343 i) i_1)) ^ 2) q384 :);
        (Plot.app q354 q385 :) :); have q387 := (@plot_fun q328 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i_2 =>
        Flag.d (F (point (q329 i) i_2 i_1)) (F (point (q329 i) i_1 i_2)) ^ 2) q386 :); (Plot.app q340 q387 :)
      have q389 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (point i i_2 i_1)) (F
        (point i i_1 i_2)) ^ 2) q388
      have q390 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (point i i_2 i_1)) (F (point i i_1 i_2)) ^ 2) q389
      have q457 := fun (q391 : Probe) (q392 : NSA.Obj.El q391.obj → NSA.Obj.El U) (q393 : Plot q392) => have q394 := (Plot.app (@legal_ravg.{0} G q391) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q391) :); have q396 := (plot_proof (fun
        (q395 : NSA.Obj.El q391.obj) => qi3) :); have q397 := (@Plot.app _ _ _ _ _ _ _ _ q394 (fun (q395 : NSA.Obj.El q391.obj) => qi3) q396 :); have q399 := (plot_proof (fun (q398 : NSA.Obj.El q391.obj) => q68) :);
        have q400 := (@Plot.app _ _ _ _ _ _ _ _ q397 (fun (q398 : NSA.Obj.El q391.obj) => q68) q399 :); have q402 := (plot_proof (fun (q401 : NSA.Obj.El q391.obj) => qi4) :); have q403 := (@Plot.app _ _ _ _ _ _ _ _ q400 (fun
        (q401 : NSA.Obj.El q391.obj) => qi4) q402 :); have q455 := (fun (q404 : Probe) (q405 : NSA.Obj.El (Arr q404.obj q391.obj)) (q406 : NSA.Obj.El q404.obj → NSA.Obj.El I) (q407 : Plot q406) => have q408 := (Plot.app
        (@legal_ravg.{0} G q404) (@legal_auto _ _ _ (NSA.instAllLegalEl q5) I q404) :); have q410 := (plot_proof (fun (q409 : NSA.Obj.El q404.obj) => qi3) :); have q411 := (@Plot.app _ _ _ _ _ _ _ _ q408 (fun (q409 : NSA.Obj.El q404.obj) =>
        qi3) q410 :); have q413 := (plot_proof (fun (q412 : NSA.Obj.El q404.obj) => q68) :); have q414 := (@Plot.app _ _ _ _ _ _ _ _ q411 (fun (q412 : NSA.Obj.El q404.obj) => q68) q413 :); have q416 := (plot_proof (fun
        (q415 : NSA.Obj.El q404.obj) => qi4) :); have q417 := (@Plot.app _ _ _ _ _ _ _ _ q414 (fun (q415 : NSA.Obj.El q404.obj) => qi4) q416 :); have q453 := (fun (q418 : Probe) (q419 : NSA.Obj.El (Arr q418.obj q404.obj))
        (q420 : NSA.Obj.El q418.obj → NSA.Obj.El I) (q421 : Plot q420) => have q422 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q418 :); have q425 := (fun (q423 : NSA.Obj.El q418.obj) => @ipair._proof_1 U q35 (q392 (ieval q405
        (ieval q419 q423))) (ipair (q406 (ieval q419 q423)) (q420 q423)) :); have q426 := (Plot.app (@legal_ieval_const q418.obj q404.obj q419 q418) (plot_id q418) :); have q427 := (Plot.app
        (@legal_ieval_const q404.obj q391.obj q405 q418) q426 :); have q428 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q39 q418) (Plot.app (Plot.asLegal q393 q418) q427) :); have q431 := (fun
        (q429 : NSA.Obj.El q418.obj) => @ipair._proof_1 I I (q406 (ieval q419 q429)) (q420 q429) :); have q432 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q38 q46 q418) (Plot.app (Plot.asLegal q407 q418) q426) :);
        have q433 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q432 q421 :); have q434 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q406 (ieval q419 i)) (q420 i)) q428
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q431 q433) :); have q435 := (@Plot.app _ _ _ _ _ _ _ _ (l q418) (fun i => point (q392 (ieval q405 (ieval q419 i))) (q406 (ieval q419 i)) (q420 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q425 q434) :); have q436 := (Plot.app (Plot.app (@Flag.legal_d G kx C q418) q422) q435 :); have q439 := (fun (q437 : NSA.Obj.El q418.obj) => @ipair._proof_1 U q35 (q392 (ieval q405
        (ieval q419 q437))) (ipair (q406 (ieval q419 q437)) (HEquiv.eval (ieval p (q392 (ieval q405 (ieval q419 q437)))) (q420 q437))) :); have q442 := (fun (q440 : NSA.Obj.El q418.obj) => @ipair._proof_1 I I (q406 (ieval q419 q440))
        (HEquiv.eval (ieval p (q392 (ieval q405 (ieval q419 q440)))) (q420 q440)) :); have q445 := (fun (q443 : NSA.Obj.El q418.obj) => @HEquiv.eval._proof_1 I I (ieval p (q392 (ieval q405 (ieval q419 q443)))) (q420 q443) :);
        have q446 := (Plot.app (@legal_ieval_const U (HPerm I) p q418) (Plot.app (Plot.asLegal q393 q418) q427) :); have q447 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q38 q46 q418) q446 :);
        have q448 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q447 q421 :); have q449 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p (q392 (ieval q405 (ieval q419 i)))) (q420 i)) q432
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q445 q448) :); have q450 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q406 (ieval q419 i)) (HEquiv.eval (ieval p (q392 (ieval q405 (ieval q419 i)))) (q420 i))) q428
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q442 q449) :); have q451 := (@Plot.app _ _ _ _ _ _ _ _ (l q418) (fun i => point (q392 (ieval q405 (ieval q419 i))) (q406 (ieval q419 i)) (HEquiv.eval (ieval p (q392 (ieval q405 (ieval q419 i))))
        (q420 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q439 q450) :); (Plot.app (@Scale.legal_pow G 2 q418) (Plot.app q436 q451) :) :); have q454 := (@plot_fun q404 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q392 (ieval q405 i)) (q406 i) j)) (F (point (q392 (ieval q405 i)) (q406 i) (HEquiv.eval (ieval p (q392
        (ieval q405 i))) j))) ^ 2) q453 :); (Plot.app q417 q454 :) :); have q456 := (@plot_fun q391 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q65 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q392 i) i_1 j)) (F (point (q392 i) i_1 (HEquiv.eval (ieval p (q392 i)) j))) ^ 2) q455 :); (Plot.app q403 q456 :)
      have q458 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q65 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1
        (HEquiv.eval (ieval p i) j))) ^ 2) q457
      have q459 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q73) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2) q458
      have q460 := Sums.add _ (Sums.add _ q327 q390) (Sums.mul_left _ 2 q459)
      have q461 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q74 q75 _ (@instSupportSupp U q73)
      have q462 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q261)) q460 True.intro q0)); intro u; 
                      (suffices q0 : ∀ (i : NSA.Obj.El I), 4 * ((((ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std false)))) (point u i j))) ^ 2) + ravg fun j => Flag.d (F
                         (point u i j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std true)))) (point u i j))) ^ 2) / 2 + ((ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair
                         (std true) (std false)))) (point u i j))) ^ 2) + ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std true) (std true)))) (point u i j))) ^ 2) / 2) / 2) = ((ravg fun j =>
                         Flag.d (F (point u i j)) (F (point (HEquiv.eval (ieval c s) u) i j)) ^ 2) + ravg fun i_1 => Flag.d ((fun j => F (point u j i)) i_1) ((fun j => F (point u i j)) i_1) ^ 2) + 2 * ravg fun j => Flag.d (F (point u i j))
                         (F (point u i (HEquiv.eval (ieval p u) j))) ^ 2 from (by
                          set_option backward.isDefEq.respectTransparency false in
                          rename_i qi1 qi2 _ _
                          let q4 : (Space.{1}) := internalSpace Dyn
                          let q19 := ProdObj I I
                          have q22 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                          let q23 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) q19
                          let q24 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q23 u
                          have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                          let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                          let q37 := Tile U I
                          let q38 := ieval (move p c) (ipair s (ipair (std false) (std false)))
                          have q41 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                          let q42 := HEquiv q37 q37
                          let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q37) q37
                          let q49 := Space.witness q4
                          have q51 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                            (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :);
                            have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :);
                            have q48 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                            have q21 := (fun (q18 : NSA.Obj.El q13.obj) => @ipair._proof_1 U q19 u (ipair (q2 (ieval q14 q18)) (q15 q18)) :); have q27 := (fun (q25 : NSA.Obj.El q13.obj) => @ipair._proof_1 I I (q2 (ieval q14 q25))
                            (q15 q25) :); have q30 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q13) (Plot.app
                            (Plot.asLegal q3 q13) q30) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q31 q16 :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q14 i)) (q15 i))
                            (@legal_auto _ _ _ q22 q24 q13) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => point u (q2 (ieval q14 i)) (q15 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q33) :); have q35 := (Plot.app (Plot.app (@Flag.legal_d G kx C q13) q17) q34 :); have q40 := (fun (q36 : NSA.Obj.El q13.obj) => @HEquiv.eval._proof_1 q37 q37 q38 (point u
                            (q2 (ieval q14 q36)) (q15 q36)) :); have q44 := (@legal_auto _ _ _ q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q42 q43 q38) q13 :);
                            have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point u (q2 (ieval q14 i)) (q15 i)) q44 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q33) :); have q46 := (@Plot.app _ _ _ _ _ _ _ _ (l q13)
                            (fun i => HEquiv.eval q38 (point u (q2 (ieval q14 i)) (q15 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q45) :); (Plot.app (@Scale.legal_pow G 2 q13) (Plot.app q35 q46) :) :); have q50 := (@plot_fun q1
                            (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point u (q2 i) j)) (F (HEquiv.eval q38
                            (point u (q2 i) j))) ^ 2) q48 :); (Plot.app q12 q50 :)
                          have q52 := @instHFiniteOfTestable _ qi1
                          have q53 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F
                            (HEquiv.eval q38 (point u i j))) ^ 2) q51
                          let q54 := HDist.measure (HDist.unif I)
                          have q55 := @HMeasure.slim_of_testable _ q54 qi1
                          have q56 := @instModMassMeasure I G (HDist.unif I)
                          have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval q38 (point u i j))) ^ 2) q53
                          let q89 := ieval (move p c) (ipair s (ipair (std false) (std true)))
                          have q98 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El I) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q58 :); have q63 := (plot_proof (fun
                            (q62 : NSA.Obj.El q58.obj) => qi1) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q58) q61) (fun (q62 : NSA.Obj.El q58.obj) => qi1) q63 :); have q66 := (plot_proof (fun
                            (q65 : NSA.Obj.El q58.obj) => q52) :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun (q65 : NSA.Obj.El q58.obj) => q52) q66 :); have q69 := (plot_proof (fun (q68 : NSA.Obj.El q58.obj) => qi2) :);
                            have q70 := (@Plot.app _ _ _ _ _ _ _ _ q67 (fun (q68 : NSA.Obj.El q58.obj) => qi2) q69 :); have q96 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q58.obj)) (q73 : NSA.Obj.El q71.obj → NSA.Obj.El I)
                            (q74 : Plot q73) => have q75 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q71 :); have q78 := (fun (q76 : NSA.Obj.El q71.obj) => @ipair._proof_1 U q19 u (ipair (q59 (ieval q72 q76)) (q73 q76)) :);
                            have q81 := (fun (q79 : NSA.Obj.El q71.obj) => @ipair._proof_1 I I (q59 (ieval q72 q79)) (q73 q79) :); have q82 := (Plot.app (@legal_ieval_const q71.obj q58.obj q72 q71) (plot_id q71) :);
                            have q83 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q71) (Plot.app (Plot.asLegal q60 q71) q82) :); have q84 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q83 q74 :);
                            have q85 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q59 (ieval q72 i)) (q73 i)) (@legal_auto _ _ _ q22 q24 q71) (@Transfer.Prog.plot_read _ _ _ _ _ _ q81 q84) :);
                            have q86 := (@Plot.app _ _ _ _ _ _ _ _ (l q71) (fun i => point u (q59 (ieval q72 i)) (q73 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q85) :); have q87 := (Plot.app (Plot.app
                            (@Flag.legal_d G kx C q71) q75) q86 :); have q91 := (fun (q88 : NSA.Obj.El q71.obj) => @HEquiv.eval._proof_1 q37 q37 q89 (point u (q59 (ieval q72 q88)) (q73 q88)) :); have q92 := (@legal_auto _ _ _ q41
                            (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q42 q43 q89) q71 :); have q93 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point u (q59 (ieval q72 i))
                            (q73 i)) q92 (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q85) :); have q94 := (@Plot.app _ _ _ _ _ _ _ _ (l q71) (fun i => HEquiv.eval q89 (point u (q59 (ieval q72 i)) (q73 i)))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q91 q93) :); (Plot.app (@Scale.legal_pow G 2 q71) (Plot.app q87 q94) :) :); have q97 := (@plot_fun q58 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i =>
                            instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point u (q59 i) j)) (F (HEquiv.eval q89 (point u (q59 i) j))) ^ 2) q96 :); (Plot.app q70 q97 :)
                          have q99 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F
                            (HEquiv.eval q89 (point u i j))) ^ 2) q98
                          have q100 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval q89 (point u i j))) ^ 2) q99
                          have q101 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q133 := ieval (move p c) (ipair s (ipair (std true) (std false)))
                          have q142 := fun (q102 : Probe) (q103 : NSA.Obj.El q102.obj → NSA.Obj.El I) (q104 : Plot q103) => have q105 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q102 :); have q107 := (plot_proof
                            (fun (q106 : NSA.Obj.El q102.obj) => qi1) :); have q108 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q102) q105) (fun (q106 : NSA.Obj.El q102.obj) => qi1) q107 :); have q110 := (plot_proof (fun
                            (q109 : NSA.Obj.El q102.obj) => q52) :); have q111 := (@Plot.app _ _ _ _ _ _ _ _ q108 (fun (q109 : NSA.Obj.El q102.obj) => q52) q110 :); have q113 := (plot_proof (fun (q112 : NSA.Obj.El q102.obj) => qi2) :);
                            have q114 := (@Plot.app _ _ _ _ _ _ _ _ q111 (fun (q112 : NSA.Obj.El q102.obj) => qi2) q113 :); have q140 := (fun (q115 : Probe) (q116 : NSA.Obj.El (Arr q115.obj q102.obj))
                            (q117 : NSA.Obj.El q115.obj → NSA.Obj.El I) (q118 : Plot q117) => have q119 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q115 :); have q122 := (fun (q120 : NSA.Obj.El q115.obj) => @ipair._proof_1 U q19 u
                            (ipair (q103 (ieval q116 q120)) (q117 q120)) :); have q125 := (fun (q123 : NSA.Obj.El q115.obj) => @ipair._proof_1 I I (q103 (ieval q116 q123)) (q117 q123) :); have q126 := (Plot.app
                            (@legal_ieval_const q115.obj q102.obj q116 q115) (plot_id q115) :); have q127 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q115) (Plot.app (Plot.asLegal q104 q115) q126) :);
                            have q128 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q127 q118 :); have q129 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q103 (ieval q116 i)) (q117 i))
                            (@legal_auto _ _ _ q22 q24 q115) (@Transfer.Prog.plot_read _ _ _ _ _ _ q125 q128) :); have q130 := (@Plot.app _ _ _ _ _ _ _ _ (l q115) (fun i => point u (q103 (ieval q116 i)) (q117 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 q129) :); have q131 := (Plot.app (Plot.app (@Flag.legal_d G kx C q115) q119) q130 :); have q135 := (fun (q132 : NSA.Obj.El q115.obj) =>
                            @HEquiv.eval._proof_1 q37 q37 q133 (point u (q103 (ieval q116 q132)) (q117 q132)) :); have q136 := (@legal_auto _ _ _ q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ≃ ρ.2) q42 q43 q133) q115 :); have q137 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point u (q103 (ieval q116 i)) (q117 i)) q136 (@Transfer.Prog.plot_read _ _ _ _ _ _ q122 q129) :);
                            have q138 := (@Plot.app _ _ _ _ _ _ _ _ (l q115) (fun i => HEquiv.eval q133 (point u (q103 (ieval q116 i)) (q117 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q135 q137) :); (Plot.app (@Scale.legal_pow G 2 q115)
                            (Plot.app q131 q138) :) :); have q141 := (@plot_fun q102 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun i j => Flag.d (F (point u (q103 i) j)) (F (HEquiv.eval q133 (point u (q103 i) j))) ^ 2) q140 :); (Plot.app q114 q141 :)
                          have q143 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F
                            (HEquiv.eval q133 (point u i j))) ^ 2) q142
                          have q144 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval q133 (point u i j))) ^ 2) q143
                          let q176 := ieval (move p c) (ipair s (ipair (std true) (std true)))
                          have q185 := fun (q145 : Probe) (q146 : NSA.Obj.El q145.obj → NSA.Obj.El I) (q147 : Plot q146) => have q148 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q145 :); have q150 := (plot_proof
                            (fun (q149 : NSA.Obj.El q145.obj) => qi1) :); have q151 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q145) q148) (fun (q149 : NSA.Obj.El q145.obj) => qi1) q150 :); have q153 := (plot_proof (fun
                            (q152 : NSA.Obj.El q145.obj) => q52) :); have q154 := (@Plot.app _ _ _ _ _ _ _ _ q151 (fun (q152 : NSA.Obj.El q145.obj) => q52) q153 :); have q156 := (plot_proof (fun (q155 : NSA.Obj.El q145.obj) => qi2) :);
                            have q157 := (@Plot.app _ _ _ _ _ _ _ _ q154 (fun (q155 : NSA.Obj.El q145.obj) => qi2) q156 :); have q183 := (fun (q158 : Probe) (q159 : NSA.Obj.El (Arr q158.obj q145.obj))
                            (q160 : NSA.Obj.El q158.obj → NSA.Obj.El I) (q161 : Plot q160) => have q162 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q158 :); have q165 := (fun (q163 : NSA.Obj.El q158.obj) => @ipair._proof_1 U q19 u
                            (ipair (q146 (ieval q159 q163)) (q160 q163)) :); have q168 := (fun (q166 : NSA.Obj.El q158.obj) => @ipair._proof_1 I I (q146 (ieval q159 q166)) (q160 q166) :); have q169 := (Plot.app
                            (@legal_ieval_const q158.obj q145.obj q159 q158) (plot_id q158) :); have q170 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q158) (Plot.app (Plot.asLegal q147 q158) q169) :);
                            have q171 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q170 q161 :); have q172 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q146 (ieval q159 i)) (q160 i))
                            (@legal_auto _ _ _ q22 q24 q158) (@Transfer.Prog.plot_read _ _ _ _ _ _ q168 q171) :); have q173 := (@Plot.app _ _ _ _ _ _ _ _ (l q158) (fun i => point u (q146 (ieval q159 i)) (q160 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q165 q172) :); have q174 := (Plot.app (Plot.app (@Flag.legal_d G kx C q158) q162) q173 :); have q178 := (fun (q175 : NSA.Obj.El q158.obj) =>
                            @HEquiv.eval._proof_1 q37 q37 q176 (point u (q146 (ieval q159 q175)) (q160 q175)) :); have q179 := (@legal_auto _ _ _ q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ≃ ρ.2) q42 q43 q176) q158 :); have q180 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i => point u (q146 (ieval q159 i)) (q160 i)) q179 (@Transfer.Prog.plot_read _ _ _ _ _ _ q165 q172) :);
                            have q181 := (@Plot.app _ _ _ _ _ _ _ _ (l q158) (fun i => HEquiv.eval q176 (point u (q146 (ieval q159 i)) (q160 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q178 q180) :); (Plot.app (@Scale.legal_pow G 2 q158)
                            (Plot.app q174 q181) :) :); have q184 := (@plot_fun q145 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                            (fun i j => Flag.d (F (point u (q146 i) j)) (F (HEquiv.eval q176 (point u (q146 i) j))) ^ 2) q183 :); (Plot.app q157 q184 :)
                          have q186 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F
                            (HEquiv.eval q176 (point u i j))) ^ 2) q185
                          have q187 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (HEquiv.eval q176 (point u i j))) ^ 2) q186
                          have q188 := Sums.add _ (Sums.div _ 2 (Sums.add _ q57 q100)) (Sums.div _ 2 (Sums.add _ q144 q187))
                          have q189 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                          have q229 := fun (q190 : Probe) (q191 : NSA.Obj.El q190.obj → NSA.Obj.El I) (q192 : Plot q191) => have q193 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q190 :); have q195 := (plot_proof
                            (fun (q194 : NSA.Obj.El q190.obj) => qi1) :); have q196 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q190) q193) (fun (q194 : NSA.Obj.El q190.obj) => qi1) q195 :); have q198 := (plot_proof (fun
                            (q197 : NSA.Obj.El q190.obj) => q52) :); have q199 := (@Plot.app _ _ _ _ _ _ _ _ q196 (fun (q197 : NSA.Obj.El q190.obj) => q52) q198 :); have q201 := (plot_proof (fun (q200 : NSA.Obj.El q190.obj) => qi2) :);
                            have q202 := (@Plot.app _ _ _ _ _ _ _ _ q199 (fun (q200 : NSA.Obj.El q190.obj) => qi2) q201 :); have q227 := (fun (q203 : Probe) (q204 : NSA.Obj.El (Arr q203.obj q190.obj))
                            (q205 : NSA.Obj.El q203.obj → NSA.Obj.El I) (q206 : Plot q205) => have q207 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q203 :); have q210 := (fun (q208 : NSA.Obj.El q203.obj) => @ipair._proof_1 U q19 u
                            (ipair (q191 (ieval q204 q208)) (q205 q208)) :); have q213 := (fun (q211 : NSA.Obj.El q203.obj) => @ipair._proof_1 I I (q191 (ieval q204 q211)) (q205 q211) :); have q214 := (Plot.app
                            (@legal_ieval_const q203.obj q190.obj q204 q203) (plot_id q203) :); have q215 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q203) (Plot.app (Plot.asLegal q192 q203) q214) :);
                            have q216 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q215 q206 :); have q217 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q191 (ieval q204 i)) (q205 i))
                            (@legal_auto _ _ _ q22 q24 q203) (@Transfer.Prog.plot_read _ _ _ _ _ _ q213 q216) :); have q218 := (@Plot.app _ _ _ _ _ _ _ _ (l q203) (fun i => point u (q191 (ieval q204 i)) (q205 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q210 q217) :); have q219 := (Plot.app (Plot.app (@Flag.legal_d G kx C q203) q207) q218 :); have q222 := (fun (q220 : NSA.Obj.El q203.obj) => @ipair._proof_1 U q19
                            (HEquiv.eval (ieval c s) u) (ipair (q191 (ieval q204 q220)) (q205 q220)) :); have q223 := (@legal_auto _ _ _ q22 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q23 (HEquiv.eval
                            (ieval c s) u)) q203 :); have q224 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q191 (ieval q204 i)) (q205 i)) q223 (@Transfer.Prog.plot_read _ _ _ _ _ _ q213 q216) :);
                            have q225 := (@Plot.app _ _ _ _ _ _ _ _ (l q203) (fun i => point (HEquiv.eval (ieval c s) u) (q191 (ieval q204 i)) (q205 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q222 q224) :); (Plot.app
                            (@Scale.legal_pow G 2 q203) (Plot.app q219 q225) :) :); have q228 := (@plot_fun q190 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                            Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point u (q191 i) j)) (F (point (HEquiv.eval (ieval c s) u) (q191 i) j)) ^ 2) q227 :); (Plot.app q202 q228 :)
                          have q230 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (point
                            (HEquiv.eval (ieval c s) u) i j)) ^ 2) q229
                          have q231 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (point (HEquiv.eval (ieval c s) u) i j)) ^ 2) q230
                          have q274 := fun (q232 : Probe) (q233 : NSA.Obj.El q232.obj → NSA.Obj.El I) (q234 : Plot q233) => have q235 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q232 :); have q237 := (plot_proof
                            (fun (q236 : NSA.Obj.El q232.obj) => qi1) :); have q238 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q232) q235) (fun (q236 : NSA.Obj.El q232.obj) => qi1) q237 :); have q240 := (plot_proof (fun
                            (q239 : NSA.Obj.El q232.obj) => q52) :); have q241 := (@Plot.app _ _ _ _ _ _ _ _ q238 (fun (q239 : NSA.Obj.El q232.obj) => q52) q240 :); have q243 := (plot_proof (fun (q242 : NSA.Obj.El q232.obj) => qi2) :);
                            have q244 := (@Plot.app _ _ _ _ _ _ _ _ q241 (fun (q242 : NSA.Obj.El q232.obj) => qi2) q243 :); have q272 := (fun (q245 : Probe) (q246 : NSA.Obj.El (Arr q245.obj q232.obj))
                            (q247 : NSA.Obj.El q245.obj → NSA.Obj.El I) (q248 : Plot q247) => have q249 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q245 :); have q252 := (fun (q250 : NSA.Obj.El q245.obj) => @ipair._proof_1 U q19 u
                            (ipair (q247 q250) (q233 (ieval q246 q250))) :); have q255 := (fun (q253 : NSA.Obj.El q245.obj) => @ipair._proof_1 I I (q247 q253) (q233 (ieval q246 q253)) :); have q256 := (Transfer.Prog.plot_push _ (fun ρ =>
                            ρ.1.2) (@legal_auto _ _ _ q28 q29 q245) q248 :); have q257 := (Plot.app (@legal_ieval_const q245.obj q232.obj q246 q245) (plot_id q245) :); have q258 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q256 (Plot.app
                            (Plot.asLegal q234 q245) q257) :); have q259 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q247 i) (q233 (ieval q246 i))) (@legal_auto _ _ _ q22 q24 q245)
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q255 q258) :); have q260 := (@Plot.app _ _ _ _ _ _ _ _ (l q245) (fun i => point u (q247 i) (q233 (ieval q246 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q252 q259) :);
                            have q261 := (Plot.app (Plot.app (@Flag.legal_d G kx C q245) q249) q260 :); have q264 := (fun (q262 : NSA.Obj.El q245.obj) => @ipair._proof_1 U q19 u (ipair (q233 (ieval q246 q262)) (q247 q262)) :);
                            have q267 := (fun (q265 : NSA.Obj.El q245.obj) => @ipair._proof_1 I I (q233 (ieval q246 q265)) (q247 q265) :); have q268 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q267 (@Transfer.Prog.plot_push q245 _ _ _ _ q247
                            (@Transfer.Prog.plot_push q245 _ _ _ _ _ (@legal_auto _ _ _ q28 q29 q245) (Plot.app (Plot.asLegal q234 q245) q257)) q248) :); have q269 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q233
                            (ieval q246 i)) (q247 i)) (@legal_auto _ _ _ q22 q24 q245) q268 :); have q270 := (@Plot.app _ _ _ _ _ _ _ _ (l q245) (fun i => point u (q233 (ieval q246 i)) (q247 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q264 q269) :); (Plot.app (@Scale.legal_pow G 2 q245) (Plot.app q261 q270) :) :); have q273 := (@plot_fun q232 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i =>
                            instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (point u i_1 (q233 i))) (F (point u (q233 i) i_1)) ^ 2) q272 :); (Plot.app q244 q273 :)
                          have q275 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => Flag.d (F (point u i_1 i)) (F
                            (point u i i_1)) ^ 2) q274
                          have q276 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun i_1 => Flag.d (F (point u i_1 i)) (F (point u i i_1)) ^ 2) q275
                          have q324 := fun (q277 : Probe) (q278 : NSA.Obj.El q277.obj → NSA.Obj.El I) (q279 : Plot q278) => have q280 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q277 :); have q282 := (plot_proof
                            (fun (q281 : NSA.Obj.El q277.obj) => qi1) :); have q283 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q277) q280) (fun (q281 : NSA.Obj.El q277.obj) => qi1) q282 :); have q285 := (plot_proof (fun
                            (q284 : NSA.Obj.El q277.obj) => q52) :); have q286 := (@Plot.app _ _ _ _ _ _ _ _ q283 (fun (q284 : NSA.Obj.El q277.obj) => q52) q285 :); have q288 := (plot_proof (fun (q287 : NSA.Obj.El q277.obj) => qi2) :);
                            have q289 := (@Plot.app _ _ _ _ _ _ _ _ q286 (fun (q287 : NSA.Obj.El q277.obj) => qi2) q288 :); have q322 := (fun (q290 : Probe) (q291 : NSA.Obj.El (Arr q290.obj q277.obj))
                            (q292 : NSA.Obj.El q290.obj → NSA.Obj.El I) (q293 : Plot q292) => have q294 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q290 :); have q297 := (fun (q295 : NSA.Obj.El q290.obj) => @ipair._proof_1 U q19 u
                            (ipair (q278 (ieval q291 q295)) (q292 q295)) :); have q300 := (fun (q298 : NSA.Obj.El q290.obj) => @ipair._proof_1 I I (q278 (ieval q291 q298)) (q292 q298) :); have q301 := (Plot.app
                            (@legal_ieval_const q290.obj q277.obj q291 q290) (plot_id q290) :); have q302 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q290) (Plot.app (Plot.asLegal q279 q290) q301) :);
                            have q303 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q302 q293 :); have q304 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q278 (ieval q291 i)) (q292 i))
                            (@legal_auto _ _ _ q22 q24 q290) (@Transfer.Prog.plot_read _ _ _ _ _ _ q300 q303) :); have q305 := (@Plot.app _ _ _ _ _ _ _ _ (l q290) (fun i => point u (q278 (ieval q291 i)) (q292 i))
                            (@Transfer.Prog.plot_read _ _ _ _ _ _ q297 q304) :); have q306 := (Plot.app (Plot.app (@Flag.legal_d G kx C q290) q294) q305 :); have q309 := (fun (q307 : NSA.Obj.El q290.obj) => @ipair._proof_1 U q19 u (ipair
                            (q278 (ieval q291 q307)) (HEquiv.eval (ieval p u) (q292 q307))) :); have q312 := (fun (q310 : NSA.Obj.El q290.obj) => @ipair._proof_1 I I (q278 (ieval q291 q310)) (HEquiv.eval (ieval p u) (q292 q310)) :);
                            have q315 := (fun (q313 : NSA.Obj.El q290.obj) => @HEquiv.eval._proof_1 I I (ieval p u) (q292 q313) :); have q316 := (@legal_auto _ _ _ q41 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                            ρ.1.2 ≃ ρ.2) (HEquiv I I) q29 (ieval p u)) q290 :); have q317 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q316 q293 :); have q318 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval
                            (ieval p u) (q292 i)) q302 (@Transfer.Prog.plot_read _ _ _ _ _ _ q315 q317) :); have q319 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q278 (ieval q291 i)) (HEquiv.eval (ieval p u)
                            (q292 i))) (@legal_auto _ _ _ q22 q24 q290) (@Transfer.Prog.plot_read _ _ _ _ _ _ q312 q318) :); have q320 := (@Plot.app _ _ _ _ _ _ _ _ (l q290) (fun i => point u (q278 (ieval q291 i)) (HEquiv.eval (ieval p u)
                            (q292 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q309 q319) :); (Plot.app (@Scale.legal_pow G 2 q290) (Plot.app q306 q320) :) :); have q323 := (@plot_fun q277 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49
                            (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point u (q278 i) j)) (F (point u (q278 i) (HEquiv.eval (ieval p u) j))) ^ 2) q322 :);
                            (Plot.app q289 q323 :)
                          have q325 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (point u i
                            (HEquiv.eval (ieval p u) j))) ^ 2) q324
                          have q326 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => Flag.d (F (point u i j)) (F (point u i (HEquiv.eval (ieval p u) j))) ^ 2) q325
                          have q327 := Sums.add _ (Sums.add _ q231 q276) (Sums.mul_left _ 2 q326)
                          have q328 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q55 q56 _ (@instSupportSupp I q54)
                          have q329 := @Scale.instIsStrictOrderedRingR G
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q188)) q327 True.intro q0)); intro i; 
                                          (suffices q0 : ∀ (i_1 : NSA.Obj.El I), 4 * (((Flag.d (F (point u i i_1)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std false)))) (point u i i_1))) ^ 2 + Flag.d (F
                                             (point u i i_1)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std false) (std true)))) (point u i i_1))) ^ 2) / 2 + (Flag.d (F (point u i i_1)) (F (HEquiv.eval (ieval (move p c) (ipair s
                                             (ipair (std true) (std false)))) (point u i i_1))) ^ 2 + Flag.d (F (point u i i_1)) (F (HEquiv.eval (ieval (move p c) (ipair s (ipair (std true) (std true))))
                                             (point u i i_1))) ^ 2) / 2) / 2) = Flag.d (F (point u i i_1)) (F (point (HEquiv.eval (ieval c s) u) i i_1)) ^ 2 + Flag.d ((fun j => F (point u j i)) i_1) ((fun j => F
                                             (point u i j)) i_1) ^ 2 + 2 * Flag.d (F (point u i i_1)) (F (point u i (HEquiv.eval (ieval p u) i_1))) ^ 2 from (by
                                              set_option backward.isDefEq.respectTransparency false in
                                              rename_i qi1 qi2 _ _
                                              let q4 : (Space.{1}) := internalSpace Dyn
                                              let q7 := ProdObj I I
                                              have q9 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                              let q10 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) q7
                                              let q11 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q10 u
                                              let q14 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                                              let q15 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q14 i
                                              let q21 := Tile U I
                                              let q22 := ieval (move p c) (ipair s (ipair (std false) (std false)))
                                              have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                              let q26 := HEquiv q21 q21
                                              let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                (GermKit.U.standard Type) Transfer.Prog.empty q21) q21
                                              have q32 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q8 := (fun
                                                (q6 : NSA.Obj.El q1.obj) => @ipair._proof_1 U q7 u (ipair i (q2 q6)) :); have q13 := (fun (q12 : NSA.Obj.El q1.obj) => @ipair._proof_1 I I i (q2 q12) :); have q16 := (Transfer.Prog.plot_push _
                                                (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q1) q3 :); have q17 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q2 i_1)) (@legal_auto _ _ _ q9 q11 q1)
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q13 q16) :); have q18 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i_1 => point u i (q2 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q17) :);
                                                have q19 := (Plot.app (Plot.app (@Flag.legal_d G kx C q1) q5) q18 :); have q24 := (fun (q20 : NSA.Obj.El q1.obj) => @HEquiv.eval._proof_1 q21 q21 q22 (point u i (q2 q20)) :);
                                                have q28 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) q26 q27 q22) q1 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                ρ.1.1.2) _ _ (fun i_1 => point u i (q2 i_1)) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q17) :); have q30 := (@Plot.app _ _ _ _ _ _ _ _ (l q1) (fun i_1 => HEquiv.eval q22 (point u i
                                                (q2 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q29) :); (Plot.app (@Scale.legal_pow G 2 q1) (Plot.app q19 q30) :)
                                              let q33 := Space.witness q4
                                              have q34 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (HEquiv.eval q22 (point u i i_1))) ^ 2) q32
                                              have q35 := @instHFiniteOfTestable _ qi1
                                              let q36 := HDist.measure (HDist.unif I)
                                              have q37 := @HMeasure.slim_of_testable _ q36 qi1
                                              have q38 := @instModMassMeasure I G (HDist.unif I)
                                              have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (HEquiv.eval q22 (point u i i_1))) ^ 2) q34
                                              let q53 := ieval (move p c) (ipair s (ipair (std false) (std true)))
                                              have q60 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El I) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q40 :); have q45 := (fun
                                                (q44 : NSA.Obj.El q40.obj) => @ipair._proof_1 U q7 u (ipair i (q41 q44)) :); have q47 := (fun (q46 : NSA.Obj.El q40.obj) => @ipair._proof_1 I I i (q41 q46) :);
                                                have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q40) q42 :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q41 i_1))
                                                (@legal_auto _ _ _ q9 q11 q40) (@Transfer.Prog.plot_read _ _ _ _ _ _ q47 q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (l q40) (fun i_1 => point u i (q41 i_1))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q49) :); have q51 := (Plot.app (Plot.app (@Flag.legal_d G kx C q40) q43) q50 :); have q55 := (fun (q52 : NSA.Obj.El q40.obj) =>
                                                @HEquiv.eval._proof_1 q21 q21 q53 (point u i (q41 q52)) :); have q56 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                ρ.1.2 ≃ ρ.2) q26 q27 q53) q40 :); have q57 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i_1 => point u i (q41 i_1)) q56 (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q49) :);
                                                have q58 := (@Plot.app _ _ _ _ _ _ _ _ (l q40) (fun i_1 => HEquiv.eval q53 (point u i (q41 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q55 q57) :);
                                                (Plot.app (@Scale.legal_pow G 2 q40) (Plot.app q51 q58) :)
                                              have q61 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (HEquiv.eval q53 (point u i i_1))) ^ 2) q60
                                              have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (HEquiv.eval q53 (point u i i_1))) ^ 2) q61
                                              have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q77 := ieval (move p c) (ipair s (ipair (std true) (std false)))
                                              have q84 := fun (q64 : Probe) (q65 : NSA.Obj.El q64.obj → NSA.Obj.El I) (q66 : Plot q65) => have q67 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q64 :); have q69 := (fun
                                                (q68 : NSA.Obj.El q64.obj) => @ipair._proof_1 U q7 u (ipair i (q65 q68)) :); have q71 := (fun (q70 : NSA.Obj.El q64.obj) => @ipair._proof_1 I I i (q65 q70) :);
                                                have q72 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q64) q66 :); have q73 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q65 i_1))
                                                (@legal_auto _ _ _ q9 q11 q64) (@Transfer.Prog.plot_read _ _ _ _ _ _ q71 q72) :); have q74 := (@Plot.app _ _ _ _ _ _ _ _ (l q64) (fun i_1 => point u i (q65 i_1))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q73) :); have q75 := (Plot.app (Plot.app (@Flag.legal_d G kx C q64) q67) q74 :); have q79 := (fun (q76 : NSA.Obj.El q64.obj) =>
                                                @HEquiv.eval._proof_1 q21 q21 q77 (point u i (q65 q76)) :); have q80 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                ρ.1.2 ≃ ρ.2) q26 q27 q77) q64 :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i_1 => point u i (q65 i_1)) q80 (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q73) :);
                                                have q82 := (@Plot.app _ _ _ _ _ _ _ _ (l q64) (fun i_1 => HEquiv.eval q77 (point u i (q65 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q81) :);
                                                (Plot.app (@Scale.legal_pow G 2 q64) (Plot.app q75 q82) :)
                                              have q85 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (HEquiv.eval q77 (point u i i_1))) ^ 2) q84
                                              have q86 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (HEquiv.eval q77 (point u i i_1))) ^ 2) q85
                                              let q100 := ieval (move p c) (ipair s (ipair (std true) (std true)))
                                              have q107 := fun (q87 : Probe) (q88 : NSA.Obj.El q87.obj → NSA.Obj.El I) (q89 : Plot q88) => have q90 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q87 :); have q92 := (fun
                                                (q91 : NSA.Obj.El q87.obj) => @ipair._proof_1 U q7 u (ipair i (q88 q91)) :); have q94 := (fun (q93 : NSA.Obj.El q87.obj) => @ipair._proof_1 I I i (q88 q93) :);
                                                have q95 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q87) q89 :); have q96 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q88 i_1))
                                                (@legal_auto _ _ _ q9 q11 q87) (@Transfer.Prog.plot_read _ _ _ _ _ _ q94 q95) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ (l q87) (fun i_1 => point u i (q88 i_1))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q96) :); have q98 := (Plot.app (Plot.app (@Flag.legal_d G kx C q87) q90) q97 :); have q102 := (fun (q99 : NSA.Obj.El q87.obj) =>
                                                @HEquiv.eval._proof_1 q21 q21 q100 (point u i (q88 q99)) :); have q103 := (@legal_auto _ _ _ q25 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                                ρ.1.2 ≃ ρ.2) q26 q27 q100) q87 :); have q104 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.1.2) _ _ (fun i_1 => point u i (q88 i_1)) q103 (@Transfer.Prog.plot_read _ _ _ _ _ _ q92 q96) :);
                                                have q105 := (@Plot.app _ _ _ _ _ _ _ _ (l q87) (fun i_1 => HEquiv.eval q100 (point u i (q88 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q104) :);
                                                (Plot.app (@Scale.legal_pow G 2 q87) (Plot.app q98 q105) :)
                                              have q108 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (HEquiv.eval q100 (point u i i_1))) ^ 2) q107
                                              have q109 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (HEquiv.eval q100 (point u i i_1))) ^ 2) q108
                                              have q110 := Sums.add _ (Sums.div _ 2 (Sums.add _ q39 q62)) (Sums.div _ 2 (Sums.add _ q86 q109))
                                              have q111 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
                                              have q131 := fun (q112 : Probe) (q113 : NSA.Obj.El q112.obj → NSA.Obj.El I) (q114 : Plot q113) => have q115 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q112 :); have q117 := (fun
                                                (q116 : NSA.Obj.El q112.obj) => @ipair._proof_1 U q7 u (ipair i (q113 q116)) :); have q119 := (fun (q118 : NSA.Obj.El q112.obj) => @ipair._proof_1 I I i (q113 q118) :);
                                                have q120 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q112) q114 :); have q121 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i
                                                (q113 i_1)) (@legal_auto _ _ _ q9 q11 q112) (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q120) :); have q122 := (@Plot.app _ _ _ _ _ _ _ _ (l q112) (fun i_1 => point u i (q113 i_1))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q121) :); have q123 := (Plot.app (Plot.app (@Flag.legal_d G kx C q112) q115) q122 :); have q126 := (fun (q124 : NSA.Obj.El q112.obj) =>
                                                @ipair._proof_1 U q7 (HEquiv.eval (ieval c s) u) (ipair i (q113 q124)) :); have q127 := (@legal_auto _ _ _ q9 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q10
                                                (HEquiv.eval (ieval c s) u)) q112 :); have q128 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q113 i_1)) q127 (@Transfer.Prog.plot_read _ _ _ _ _ _ q119 q120) :);
                                                have q129 := (@Plot.app _ _ _ _ _ _ _ _ (l q112) (fun i_1 => point (HEquiv.eval (ieval c s) u) i (q113 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q126 q128) :);
                                                (Plot.app (@Scale.legal_pow G 2 q112) (Plot.app q123 q129) :)
                                              have q132 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (point (HEquiv.eval (ieval c s) u) i i_1)) ^ 2) q131
                                              have q133 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (point (HEquiv.eval (ieval c s) u) i i_1)) ^ 2) q132
                                              have q142 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                              have q156 := fun (q134 : Probe) (q135 : NSA.Obj.El q134.obj → NSA.Obj.El I) (q136 : Plot q135) => have q137 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q134 :); have q139 := (fun
                                                (q138 : NSA.Obj.El q134.obj) => @ipair._proof_1 U q7 u (ipair (q135 q138) i) :); have q141 := (fun (q140 : NSA.Obj.El q134.obj) => @ipair._proof_1 I I (q135 q140) i :);
                                                have q143 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q142 q14 q134) q136 :); have q144 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q143 (@legal_auto _ _ _
                                                (NSA.instAllLegalEl I) i q134) :); have q145 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair (q135 i_1) i) (@legal_auto _ _ _ q9 q11 q134)
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q141 q144) :); have q146 := (@Plot.app _ _ _ _ _ _ _ _ (l q134) (fun i_1 => point u (q135 i_1) i) (@Transfer.Prog.plot_read _ _ _ _ _ _ q139 q145) :);
                                                have q147 := (Plot.app (Plot.app (@Flag.legal_d G kx C q134) q137) q146 :); have q149 := (fun (q148 : NSA.Obj.El q134.obj) => @ipair._proof_1 U q7 u (ipair i (q135 q148)) :); have q151 := (fun
                                                (q150 : NSA.Obj.El q134.obj) => @ipair._proof_1 I I i (q135 q150) :); have q152 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q134) q136 :);
                                                have q153 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q135 i_1)) (@legal_auto _ _ _ q9 q11 q134) (@Transfer.Prog.plot_read _ _ _ _ _ _ q151 q152) :);
                                                have q154 := (@Plot.app _ _ _ _ _ _ _ _ (l q134) (fun i_1 => point u i (q135 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q149 q153) :);
                                                (Plot.app (@Scale.legal_pow G 2 q134) (Plot.app q147 q154) :)
                                              have q157 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i_1 i)) (F
                                                (point u i i_1)) ^ 2) q156
                                              have q158 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i_1 i)) (F (point u i i_1)) ^ 2) q157
                                              have q186 := fun (q159 : Probe) (q160 : NSA.Obj.El q159.obj → NSA.Obj.El I) (q161 : Plot q160) => have q162 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q159 :); have q164 := (fun
                                                (q163 : NSA.Obj.El q159.obj) => @ipair._proof_1 U q7 u (ipair i (q160 q163)) :); have q166 := (fun (q165 : NSA.Obj.El q159.obj) => @ipair._proof_1 I I i (q160 q165) :);
                                                have q167 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q9 q15 q159) q161 :); have q168 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i
                                                (q160 i_1)) (@legal_auto _ _ _ q9 q11 q159) (@Transfer.Prog.plot_read _ _ _ _ _ _ q166 q167) :); have q169 := (@Plot.app _ _ _ _ _ _ _ _ (l q159) (fun i_1 => point u i (q160 i_1))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q164 q168) :); have q170 := (Plot.app (Plot.app (@Flag.legal_d G kx C q159) q162) q169 :); have q173 := (fun (q171 : NSA.Obj.El q159.obj) =>
                                                @ipair._proof_1 U q7 u (ipair i (HEquiv.eval (ieval p u) (q160 q171))) :); have q176 := (fun (q174 : NSA.Obj.El q159.obj) => @ipair._proof_1 I I i (HEquiv.eval (ieval p u) (q160 q174)) :);
                                                have q179 := (fun (q177 : NSA.Obj.El q159.obj) => @HEquiv.eval._proof_1 I I (ieval p u) (q160 q177) :); have q180 := (@legal_auto _ _ _ q25 (Transfer.Prog.push
                                                ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q14 (ieval p u)) q159 :); have q181 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q180 q161 :);
                                                have q182 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p u) (q160 i)) (@legal_auto _ _ _ q9 q15 q159) (@Transfer.Prog.plot_read _ _ _ _ _ _ q179 q181) :);
                                                have q183 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (HEquiv.eval (ieval p u) (q160 i_1))) (@legal_auto _ _ _ q9 q11 q159)
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q176 q182) :); have q184 := (@Plot.app _ _ _ _ _ _ _ _ (l q159) (fun i_1 => point u i (HEquiv.eval (ieval p u) (q160 i_1)))
                                                (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q183) :); (Plot.app (@Scale.legal_pow G 2 q159) (Plot.app q170 q184) :)
                                              have q187 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q33 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Flag.d (F (point u i i_1)) (F
                                                (point u i (HEquiv.eval (ieval p u) i_1))) ^ 2) q186
                                              have q188 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i_1 => Flag.d (F (point u i i_1)) (F (point u i (HEquiv.eval (ieval p u) i_1))) ^ 2) q187
                                              have q189 := Sums.add _ (Sums.add _ q133 q158) (Sums.mul_left _ 2 q188)
                                              have q190 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q37 q38 _ (@instSupportSupp I q36)
                                              have q191 := @Scale.instIsStrictOrderedRingR G
                                              exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.mul_left _ 4 (Sums.div _ 2 q110)) q189 True.intro q0)); intro j
  have A : move p c (ipair s (ipair (std false) (std false))) (point u i j) =
      point (c s u) i j := by (suffices q0 : ∀ {x23 : Type}, ∀ {x24 : Type}, ∀ {x25 : Type}, ∀ (x26 : x23 → x24 ≃ x24), ∀ (x27 : x25 → x23 ≃ x23), ∀ (x28 : x25), ∀ (x29 : x23), ∀ (x30 : x24), ∀ (x31 : x24), @Eq (x23 × x24 × x24)
                                 (@DFunLike.coe (x23 × x24 × x24 ≃ x23 × x24 × x24) (x23 × x24 × x24) (fun x => x23 × x24 × x24) _ (Std.move x26 x27 (x28, false, false)) (x29, x30, x31)) (DFunLike.coe (x27 x28) x29, x30, x31) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q4 := GermKit.U.standard Type
                                  let q40 := Tile U I
                                  let q41 := HPerm q40
                                  let q42 := ProdObj Bit Bit
                                  let q43 := std false
                                  let q44 := ipair q43 q43
                                  let q45 := ipair s q44
                                  let q46 := ieval (move p c) q45
                                  let q51 := ProdObj I I
                                  have q118 := fun (q65 : ShelfModel.Stage) => have q116 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q65 U q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q66
                                    (@Transfer.Prog.models_empty q65) q67 :); have q114 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65 I q68) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q68
                                    (@Transfer.Prog.models_empty q65) q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q68 q71 q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q72 :);
                                    have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q68 i ≃ q68 i) q70 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :);
                                    have q113 := (fun (q76 : Reidx q65) (q77 : (i : ShelfModel.Sample) → q66 (q76.run i) → q68 (q76.run i) ≃ q68 (q76.run i)) (q78 : Rep q76.stage p q77) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ U _ (fun i => q66 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q67 q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q66 (q76.run i)) q82
                                    (Rep.reidx q67 q76) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q83 :); have q111 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q76.stage J q79) =>
                                    have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q79 (@Transfer.Prog.models_empty q76.stage) q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i =>
                                    q66 (q76.run i) ≃ q66 (q76.run i)) q81 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q110 := (fun (q87 : Reidx q76.stage) (q88 : (i : ShelfModel.Sample) → q79
                                    (q87.run i) → q66 (q76.run (q87.run i)) ≃ q66 (q76.run (q87.run i))) (q89 : Rep q87.stage c q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q66 (q76.run (q87.run i)))
                                    (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q67 q76) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q68 (q76.run (q87.run i))) q90 (Rep.reidx
                                    (Rep.reidx q69 q76) q87) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q79 (q87.run i)) q91 (Rep.reidx q80 q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q77 (q87.run i)) q92 (@Rep.reidx _ _ _ p q77 q78 q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)
                                    (Net U J) _ c _ q88 q93 q89 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q79 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q80 q87) :);
                                    have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q87.stage) (@Transfer.tr_std q87.stage Type Bool) :);
                                    have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q96 (@Transfer.tr_std q87.stage Type Bool) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Bool × Bool) q95 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q79 (q87.run i) × Bool × Bool) (@Transfer.Prog.models_empty q87.stage) q100 :);
                                    have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) q90 (@Transfer.Prog.rep_readType _ _ _ _ _
                                    (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q69 q76) q87)) (Rep.reidx
                                    (Rep.reidx q69 q76) q87))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q66 (q76.run
                                    (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q66
                                    (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) q104 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q105 :);
                                    have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => q66 (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) ≃ q66 (q76.run (q87.run i)) × q68 (q76.run
                                    (q87.run i)) × q68 (q76.run (q87.run i))) q101 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (@Transfer.Prog.fits q87.stage
                                    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.2 × Bool × Bool → Equiv.Perm
                                    (ρ.1.1.1.1.2 × ρ.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
                                    ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) I) J) p) c)
                                    (Net q40 (Key J)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q66 (q76.run (q87.run i))⟩, q68 (q76.run (q87.run i))⟩, q79 (q87.run i)⟩, q77 (q87.run i)⟩, q88 i⟩) q94 q108 :); (Transfer.doneBase q87.stage _ q109 :) :);
                                    (Transfer.discharge _ _ (Net U J) _ _ q86 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage (Type 1) Type) q111 :) :); (Transfer.discharge _ _ (Net I U) _ _ q75 q113 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q116 :)
                                  have q142 := @ipair._proof_1 U q51 (HEquiv.eval (ieval c s) u) (ipair i j)
                                  have q177 := fun (q1 : ShelfModel.Stage) => have q175 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q173 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5
                                    (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :);
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q171 := (fun
                                    (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q170 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) → q5 (q15.run i) ≃ q5 (q15.run i)) (q17 : Rep q15.stage p q16) =>
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.models_push _
                                    (fun ρ => Type) q4 _ U _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
                                    (q15.run i)) q19 (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2
                                    (q15.run i) ≃ q2 (q15.run i)) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q169 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → q7
                                    (q15.run (q24.run i)) → q2 (q15.run (q24.run i)) ≃ q2 (q15.run (q24.run i))) (q26 : Rep q24.stage c q25) => have q167 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q7 (q15.run (q24.run
                                    (q27.run i)))) (q29 : Rep q27.stage s q28) => have q165 := (fun (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → q2 (q15.run (q24.run (q27.run (q30.run i))))) (q32 : Rep q30.stage u q31) =>
                                    have q33 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q24) q27) q30 :); have q164 := (fun (q34 : Reidx q30.stage) (q35 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run (q30.run
                                    (q34.run i)))))) (q36 : Rep q34.stage i q35) => have q119 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q24) q27) q30) q34 :); have q162 := (fun
                                    (q37 : Reidx q34.stage) (q38 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) (q39 : Rep q37.stage j q38) => have q47 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ U _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _
                                    (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q24) q27) q30) q34) q37) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q33 q34) q37) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5
                                    (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q48 (Rep.reidx (@Rep.reidx _ q4 _ I _ q33 q34) q37) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :);
                                    have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))) q47 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q2 (q15.run
                                    (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))))
                                    (@Transfer.Prog.models_empty q37.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run
                                    (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q54 q53 :); have q56 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _
                                    (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q8 q15) q24) q27) q30) q34) q37 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q37.stage)
                                    (@Transfer.tr_std q37.stage Type Bool) :); have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q37.stage Type Bool) :);
                                    have q60 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Bool × Bool) q57 q60 :);
                                    have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run
                                    (q34.run (q37.run i)))))) × Bool × Bool) (@Transfer.Prog.models_empty q37.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => q2 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q63
                                    (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :); have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q47
                                    (Rep.reidx (@Rep.reidx _ q4 _ I _ q33 q34) q37) :); have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))) q120 q56 :); have q122 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) q121
                                    (Rep.reidx q119 q37) :); have q123 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q25 q26 q27) q30) q34) q37 :); have q124 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q25 (q27.run (q30.run (q34.run (q37.run i))))) q122 q123 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (Transfer.doneClose _ _ q118) _ q124 :); have q126 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) q41) (Transfer.Prog.push
                                    ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) q41) (move p c) (fun i => ⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run
                                    (q34.run (q37.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run
                                    (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run
                                    (q27.run (q30.run (q34.run (q37.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run (q37.run i)))))) q64 q125 :);
                                    have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ s _ (fun i => q28 (q30.run (q34.run (q37.run i)))) q61 (@Rep.reidx _ J _ s _ (@Rep.reidx _ J _ s _
                                    (@Rep.reidx _ J _ s q28 q29 q30) q34) q37) :); have q128 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit q43 q43) _ (@Transfer.Prog.models_push _ _ _ _ _ q43 _ _
                                    (@Transfer.Prog.models_push _ _ _ _ _ q43 _ _ q59 (@Transfer.tr_std _ Bool _)) (@Transfer.tr_std _ Bool _)) :); have q129 := (@Transfer.Prog.models_push q37.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                    Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) q42) s) q44 (fun i => ⟨⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, Bool × Bool⟩, q28
                                    (q30.run (q34.run (q37.run i)))⟩) (fun i => (false, false)) q127 q128 :); have q130 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J q42 s q44) _ q129 :);
                                    have q131 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Key J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                    (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) q41) (move p c)) q45
                                    (fun i => ⟨⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run
                                    (q37.run i)))))⟩) (fun i => (q28 (q30.run (q34.run (q37.run i))), false, false)) q126 q130 :); have q132 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Key J) q41 (move p c) q45) _ q131 :);
                                    have q133 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q40 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                                    (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q40) q40) q46 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run
                                    (q34.run (q37.run i))))) (q28 (q30.run (q34.run (q37.run i))), false, false)) q55 q132 :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q35 (q37.run i)) q49
                                    (@Rep.reidx _ I _ i q35 q36 q37) :); have q135 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ j _ q38 q134 q39 :); have q136 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I I i j) _ q135 :);
                                    have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ u _ (fun i => q31 (q34.run (q37.run i))) q52 (@Rep.reidx _ U _ u _ (@Rep.reidx _ U _ u q31 q32 q34) q37) :);
                                    have q138 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) u) (ipair i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run
                                    (q27.run (q30.run (q34.run (q37.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q31 (q34.run
                                    (q37.run i))⟩) (fun i => (q35 (q37.run i), q38 i)) q137 q136 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q51 u (ipair i j)) _ q138 :);
                                    have q140 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q40 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                    ρ.1.2 ≃ ρ.2) (HEquiv q40 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q40) q40) q46) (point u i j) (fun i =>
                                    ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run (q37.run i))))) (q28 (q30.run (q34.run (q37.run i))), false, false)⟩) (fun i => (q31
                                    (q34.run (q37.run i)), q35 (q37.run i), q38 i)) q133 q139 :); have q141 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q40 q40 q46 (point u i j)) _ q140 :);
                                    have q143 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q47 (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _
                                    (@Rep.reidx _ q4 _ U _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q24) q27) q30) q34) q37) :); have q144 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 (q15.run (q24.run
                                    (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q57 (@Transfer.Prog.rep_readType _ _ _ _ _ q143) :);
                                    have q145 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr J (HPerm U)) _ c _ (fun i => q25 (q27.run (q30.run (q34.run (q37.run i))))) q144 q123 :); have q146 := (Rep.reidx
                                    (@Rep.reidx _ J _ s _ (@Rep.reidx _ J _ s q28 q29 q30) q34) q37 :); have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) J _ s _ (fun i => q28 (q30.run (q34.run (q37.run i)))) q145 q146 :);
                                    have q148 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 J (HPerm U) c s) _ q147 :); have q149 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                    (HEquiv U U) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) U) (ieval c s) (fun i => ⟨⟨PUnit.unit, q2 (q15.run
                                    (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩) (fun i => q25 (q27.run (q30.run (q34.run (q37.run i)))) (q28 (q30.run (q34.run
                                    (q37.run i))))) q143 q148 :); have q150 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ (fun i => q31 (q34.run (q37.run i))) q149 (@Rep.reidx _ U _ u _ (@Rep.reidx _ U _ u q31 q32 q34) q37) :);
                                    have q151 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 U U (ieval c s) u) _ q150 :); have q152 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                                    ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) (HEquiv.eval (ieval c s) u) (fun i => ⟨⟨PUnit.unit, q2
                                    (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩)
                                    (fun i => DFunLike.coe (q25 (q27.run (q30.run (q34.run (q37.run i)))) (q28 (q30.run (q34.run (q37.run i))))) (q31 (q34.run (q37.run i)))) q52 q151 :); have q153 := (@Transfer.Prog.models_push q37.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                                    Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) (HEquiv.eval (ieval c s) u)) (ipair i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q30.run (q34.run
                                    (q37.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, DFunLike.coe (q25 (q27.run (q30.run (q34.run
                                    (q37.run i)))) (q28 (q30.run (q34.run (q37.run i))))) (q31 (q34.run (q37.run i)))⟩) (fun i => (q35 (q37.run i), q38 i)) q152 q136 :); have q154 := (Transfer.tr_eq _ _ (HEquiv.eval q46 (point u i j))
                                    (point (HEquiv.eval (ieval c s) u) i j) _ _ q141 (Transfer.Prog.rep_read _ _ _ _ _ q142 _ q153) :); have q160 := (fun (q155 : ShelfModel.Sample) => let q156 := (q30.run (q34.run (q37.run q155)) :);
                                    let q157 := (q24.run (q27.run q156) :); let q158 := (q15.run q157 :); (@q0 (q2 q158) (q5 q158) (q7 q158) (q16 q157) (q25 (q27.run q156)) (q28 q156) (q31 (q34.run (q37.run q155))) (q35 (q37.run q155))
                                    (q38 q155) :) :); (Transfer.doneBase q37.stage _ (Transfer.finish _ _ q154 q160) :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ I _ q33 q34) q162 :) :);
                                    (Transfer.discharge _ _ _ _ _ q33 q164 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q24) q27) q165 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx
                                    (Rep.reidx q8 q15) q24) q167 :) :); (Transfer.discharge _ _ (Net U J) _ _ q23 q169 :) :); (Transfer.discharge _ _ (Net I U) _ _ q14 q170 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1
                                    (Type 1) Type) q171 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q173 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q175 :)
                                  exact Transfer.doneClose _ _ q177); rename_i qc5 qc4 qc3 qc2 qc1 qc0; clear U I J qc5 qc4 qc3 qc2 qc1 qc0 F p c l cost s trip u i j; intro U I J p c s u i j); rfl
  have B : move p c (ipair s (ipair (std false) (std true))) (point u i j) =
      point u j i := by (suffices q0 : ∀ {x24 : Type}, ∀ {x25 : Type}, ∀ {x26 : Type}, ∀ (x27 : x24 → x25 ≃ x25), ∀ (x28 : x26 → x24 ≃ x24), ∀ (x29 : x26), ∀ (x30 : x24), ∀ (x31 : x25), ∀ (x32 : x25), @Eq (x24 × x25 × x25) (@DFunLike.coe
                           (x24 × x25 × x25 ≃ x24 × x25 × x25) (x24 × x25 × x25) (fun x => x24 × x25 × x25) _ (Std.move x27 x28 (x29, false, true)) (x30, x31, x32)) (x30, x32, x31) from (by
                            set_option backward.isDefEq.respectTransparency false in
                            let q4 := GermKit.U.standard Type
                            let q40 := Tile U I
                            let q41 := HPerm q40
                            let q42 := ProdObj Bit Bit
                            let q43 := ipair (std false) (std true)
                            let q44 := ipair s q43
                            let q45 := ieval (move p c) q44
                            let q50 := ProdObj I I
                            have q117 := fun (q64 : ShelfModel.Stage) => have q115 := (fun (q65 : ShelfModel.Sample → Type) (q66 : Rep q64 U q65) => have q69 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q65
                              (@Transfer.Prog.models_empty q64) q66 :); have q113 := (fun (q67 : ShelfModel.Sample → Type) (q68 : Rep q64 I q67) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q67
                              (@Transfer.Prog.models_empty q64) q68 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q67 q70 q68 :); have q72 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q71 :);
                              have q73 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q67 i ≃ q67 i) q69 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q73 :); have q112 := (fun
                              (q75 : Reidx q64) (q76 : (i : ShelfModel.Sample) → q65 (q75.run i) → q67 (q75.run i) ≃ q67 (q75.run i)) (q77 : Rep q75.stage p q76) => have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i =>
                              q65 (q75.run i)) (@Transfer.Prog.models_empty q75.stage) (Rep.reidx q66 q75) :); have q82 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q65 (q75.run i)) q81 (Rep.reidx q66 q75) :);
                              have q83 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q82 :); have q110 := (fun (q78 : ShelfModel.Sample → Type) (q79 : Rep q75.stage J q78) => have q80 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ J _ q78 (@Transfer.Prog.models_empty q75.stage) q79 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q65 (q75.run i) ≃ q65 (q75.run i)) q80 q83 :);
                              have q85 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q84 :); have q109 := (fun (q86 : Reidx q75.stage) (q87 : (i : ShelfModel.Sample) → q78 (q86.run i) → q65 (q75.run (q86.run i)) ≃ q65 (q75.run
                              (q86.run i))) (q88 : Rep q86.stage c q87) => have q89 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q65 (q75.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx
                              (Rep.reidx q66 q75) q86) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q67 (q75.run (q86.run i))) q89 (Rep.reidx (Rep.reidx q68 q75) q86) :);
                              have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q78 (q86.run i)) q90 (Rep.reidx q79 q86) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)
                              (Net I U) _ p _ (fun i => q76 (q86.run i)) q91 (@Rep.reidx _ _ _ p q76 q77 q86) :); have q93 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ q87 q92 q88 :);
                              have q94 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q78 (q86.run i)) (@Transfer.Prog.models_empty q86.stage) (Rep.reidx q79 q86) :); have q95 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q86.stage) (@Transfer.tr_std q86.stage Type Bool) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q95
                              (@Transfer.tr_std q86.stage Type Bool) :); have q97 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q96 :); have q98 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i =>
                              Bool × Bool) q94 q97 :); have q99 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q98 :); have q100 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q78
                              (q86.run i) × Bool × Bool) (@Transfer.Prog.models_empty q86.stage) q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q50 _ (fun i => q67 (q75.run (q86.run i)) × q67 (q75.run
                              (q86.run i))) q89 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q86.stage) (Rep.reidx
                              (Rep.reidx q68 q75) q86)) (Rep.reidx (Rep.reidx q68 q75) q86))) :); have q102 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ q40 _ (fun i => q65 (q75.run (q86.run i)) × q67 (q75.run (q86.run i)) × q67 (q75.run (q86.run i))) (@Transfer.Prog.models_empty q86.stage) q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ q40 _ (fun i => q65 (q75.run (q86.run i)) × q67 (q75.run (q86.run i)) × q67 (q75.run (q86.run i))) q103 q102 :); have q105 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q104 :);
                              have q106 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => q65 (q75.run (q86.run i)) × q67 (q75.run (q86.run i)) × q67 (q75.run (q86.run i)) ≃ q65 (q75.run (q86.run i)) × q67 (q75.run
                              (q86.run i)) × q67 (q75.run (q86.run i))) q100 q105 :); have q107 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q106 :); have q108 := (@Transfer.Prog.fits q86.stage
                              ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.2 × Bool × Bool → Equiv.Perm (ρ.1.1.1.1.2 × ρ.1.1.1.2 × ρ.1.1.1.2))
                              (fun ρ => Std.move ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push
                              ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) I) J) p) c) (Net q40 (Key J)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q65 (q75.run (q86.run i))⟩, q67
                              (q75.run (q86.run i))⟩, q78 (q86.run i)⟩, q76 (q86.run i)⟩, q87 i⟩) q93 q107 :); (Transfer.doneBase q86.stage _ q108 :) :); (Transfer.discharge _ _ (Net U J) _ _ q85 q109 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q75.stage (Type 1) Type) q110 :) :); (Transfer.discharge _ _ (Net I U) _ _ q74 q112 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64
                              (Type 1) Type) q113 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q64 (Type 1) Type) q115 :)
                            have q169 := fun (q1 : ShelfModel.Stage) => have q167 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2
                              (@Transfer.Prog.models_empty q1) q3 :); have q165 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5
                              (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :);
                              have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q163 := (fun
                              (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q162 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) → q5 (q15.run i) ≃ q5 (q15.run i)) (q17 : Rep q15.stage p q16) =>
                              have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.models_push _ (fun ρ =>
                              Type) q4 _ U _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q15.run i)) q19
                              (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2 (q15.run i) ≃ q2
                              (q15.run i)) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q161 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → q7 (q15.run (q24.run i)) → q2
                              (q15.run (q24.run i)) ≃ q2 (q15.run (q24.run i))) (q26 : Rep q24.stage c q25) => have q159 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q7 (q15.run (q24.run (q27.run i))))
                              (q29 : Rep q27.stage s q28) => have q157 := (fun (q30 : Reidx q27.stage) (q31 : (i : ShelfModel.Sample) → q2 (q15.run (q24.run (q27.run (q30.run i))))) (q32 : Rep q30.stage u q31) => have q33 := (Rep.reidx
                              (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q24) q27) q30 :); have q156 := (fun (q34 : Reidx q30.stage) (q35 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run (q30.run (q34.run i))))))
                              (q36 : Rep q34.stage i q35) => have q118 := (Rep.reidx (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q24) q27) q30) q34 :); have q154 := (fun (q37 : Reidx q34.stage)
                              (q38 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) (q39 : Rep q37.stage j q38) => have q46 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
                              (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _ (Rep.reidx (Rep.reidx
                              (Rep.reidx q3 q15) q24) q27) q30) q34) q37) :); have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))))
                              (@Transfer.Prog.models_empty q37.stage) (@Rep.reidx _ q4 _ I _ (@Rep.reidx _ q4 _ I _ q33 q34) q37) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run
                              (q30.run (q34.run (q37.run i))))))) q47 (Rep.reidx (@Rep.reidx _ q4 _ I _ q33 q34) q37) :); have q49 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q48 :); have q51 := (Transfer.Prog.models_push _
                              (fun ρ => Type) q4 _ q50 _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q46 q49 :);
                              have q52 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q51 :); have q53 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) (@Transfer.Prog.models_empty q37.stage) q52 :);
                              have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q40 _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q53 q52 :); have q55 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx
                              (Rep.reidx q8 q15) q24) q27) q30) q34) q37 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))))
                              (@Transfer.Prog.models_empty q37.stage) q55 :); have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q37.stage)
                              (@Transfer.tr_std q37.stage Type Bool) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q57 (@Transfer.tr_std q37.stage Type Bool) :);
                              have q59 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q58 :); have q60 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => Bool × Bool) q56 q59 :);
                              have q61 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q60 :); have q62 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × Bool × Bool) (@Transfer.Prog.models_empty q37.stage) q61 :); have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q41 _ (fun i => q2 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q62 (@Transfer.Prog.rep_readType _ _ _ _ _ q54) :);
                              have q119 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q46 (Rep.reidx (@Rep.reidx _ q4 _ I _ q33 q34) q37) :);
                              have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))) q119 q55 :); have q121 := (Transfer.Prog.models_push _ (fun ρ =>
                              ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) q120 (Rep.reidx q118 q37) :); have q122 := (Rep.reidx (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c _
                              (@Rep.reidx _ _ _ c q25 q26 q27) q30) q34) q37 :); have q123 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q25 (q27.run (q30.run (q34.run
                              (q37.run i))))) q121 q122 :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q117) _ q123 :); have q125 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type)
                              (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) q41) (move p c) (fun i =>
                              ⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run
                              (q37.run i)))))) q63 q124 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ s _ (fun i => q28 (q30.run (q34.run (q37.run i)))) q60 (@Rep.reidx _ J _ s _ (@Rep.reidx _ J _ s _
                              (@Rep.reidx _ J _ s q28 q29 q30) q34) q37) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit (std false) (std true)) _ (@Transfer.Prog.models_push _ _ _ _ _ _ _ _
                              (@Transfer.Prog.models_push _ _ _ _ _ _ _ _ q58 (@Transfer.tr_std _ Bool _)) (@Transfer.tr_std _ Bool _)) :); have q128 := (@Transfer.Prog.models_push q37.stage
                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q42 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ =>
                              Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) q42) s) q43 (fun i => ⟨⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, Bool × Bool⟩, q28
                              (q30.run (q34.run (q37.run i)))⟩) (fun i => (false, true)) q126 q127 :); have q129 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J q42 s q43) _ q128 :);
                              have q130 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Key J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ =>
                              ρ.1.2 → ρ.2) (Arr (Key J) q41) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) q41) (move p c)) q44 (fun i =>
                              ⟨⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run (q37.run i)))))⟩)
                              (fun i => (q28 (q30.run (q34.run (q37.run i))), false, true)) q125 q129 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Key J) q41 (move p c) q44) _ q130 :);
                              have q132 := (@Transfer.Prog.models_push q37.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q40 q40) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4
                              (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q40) q40) q45 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run
                              (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run
                              (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) (q25 (q27.run (q30.run (q34.run
                              (q37.run i))))) (q28 (q30.run (q34.run (q37.run i))), false, true)) q54 q131 :); have q133 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q35 (q37.run i)) q48
                              (@Rep.reidx _ I _ i q35 q36 q37) :); have q134 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ j _ q38 q133 q39 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I I i j) _ q134 :);
                              have q136 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ u _ (fun i => q31 (q34.run (q37.run i))) q51 (@Rep.reidx _ U _ u _ (@Rep.reidx _ U _ u q31 q32 q34) q37) :);
                              have q137 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q50 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q50) u) (ipair i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run
                              (q30.run (q34.run (q37.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q31 (q34.run (q37.run i))⟩) (fun i =>
                              (q35 (q37.run i), q38 i)) q136 q135 :); have q138 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q50 u (ipair i j)) _ q137 :); have q139 := (@Transfer.Prog.models_push q37.stage
                              ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q40 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q40 q40) (Transfer.Prog.push
                              ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q40) q40) q45) (point u i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q30.run
                              (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q30.run (q34.run
                              (q37.run i)))))) (q25 (q27.run (q30.run (q34.run (q37.run i))))) (q28 (q30.run (q34.run (q37.run i))), false, true)⟩) (fun i => (q31 (q34.run (q37.run i)), q35 (q37.run i), q38 i)) q132 q138 :);
                              have q140 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q40 q40 q45 (point u i j)) _ q139 :); have q141 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ j _ q38 q48 q39 :);
                              have q142 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _ (fun i => q35 (q37.run i)) q141 (Rep.reidx q36 q37) :); have q143 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I I j i) _ q142 :);
                              have q144 := (@Transfer.Prog.models_push q37.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q50 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
                              (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q50) u) (ipair j i) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run
                              (q30.run (q34.run (q37.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i)))))) × q5 (q15.run (q24.run (q27.run (q30.run (q34.run (q37.run i))))))⟩, q31 (q34.run (q37.run i))⟩) (fun i =>
                              (q38 i, q35 (q37.run i))) q136 q143 :); have q145 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q50 u (ipair j i)) _ q144 :); have q146 := (Transfer.tr_eq _ _ (HEquiv.eval q45 (point u i j))
                              (point u j i) _ _ q140 q145 :); have q152 := (fun (q147 : ShelfModel.Sample) => let q148 := (q30.run (q34.run (q37.run q147)) :); let q149 := (q24.run (q27.run q148) :); let q150 := (q15.run q149 :); (@q0
                              (q2 q150) (q5 q150) (q7 q150) (q16 q149) (q25 (q27.run q148)) (q28 q148) (q31 (q34.run (q37.run q147))) (q35 (q37.run q147)) (q38 q147) :) :); (Transfer.doneBase q37.stage _
                              (Transfer.finish _ _ q146 q152) :) :); (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ I _ q33 q34) q154 :) :); (Transfer.discharge _ _ _ _ _ q33 q156 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
                              (Rep.reidx q3 q15) q24) q27) q157 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q15) q24) q159 :) :); (Transfer.discharge _ _ (Net U J) _ _ q23 q161 :) :); (Transfer.discharge _ _
                              (Net I U) _ _ q14 q162 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q163 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q165 :) :);
                              (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q167 :)
                            exact Transfer.doneClose _ _ q169); rename_i qc5 qc4 qc3 qc2 qc1 qc0; clear U I J qc5 qc4 qc3 qc2 qc1 qc0 F p c l cost s trip u i j A; intro U I J p c s u i j); rfl
  have C (b) : move p c (ipair s (ipair (std true) b)) (point u i j) =
      point u i (p u j) := by (suffices q0 : ∀ {x26 : Type}, ∀ {x27 : Type}, ∀ {x28 : Type}, ∀ (x29 : x26 → x27 ≃ x27), ∀ (x30 : x28 → x26 ≃ x26), ∀ (x31 : x28), ∀ (x32 : Bool), ∀ (x33 : x26), ∀ (x34 : x27), ∀ (x35 : x27), @Eq
                                 (x26 × x27 × x27) (@DFunLike.coe (x26 × x27 × x27 ≃ x26 × x27 × x27) (x26 × x27 × x27) (fun x => x26 × x27 × x27) _ (Std.move x29 x30 (x31, true, x32)) (x33, x34, x35)) (x33, x34, DFunLike.coe
                                 (x29 x33) x35) from (by
                                  set_option backward.isDefEq.respectTransparency false in
                                  let q4 := GermKit.U.standard Type
                                  let q42 := Tile U I
                                  let q43 := HPerm q42
                                  let q44 := ProdObj Bit Bit
                                  let q45 := ipair s (ipair (std true) b)
                                  let q46 := ieval (move p c) q45
                                  let q51 := ProdObj I I
                                  have q118 := fun (q65 : ShelfModel.Stage) => have q116 := (fun (q66 : ShelfModel.Sample → Type) (q67 : Rep q65 U q66) => have q70 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q66
                                    (@Transfer.Prog.models_empty q65) q67 :); have q114 := (fun (q68 : ShelfModel.Sample → Type) (q69 : Rep q65 I q68) => have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q68
                                    (@Transfer.Prog.models_empty q65) q69 :); have q72 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q68 q71 q69 :); have q73 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q72 :);
                                    have q74 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q68 i ≃ q68 i) q70 q73 :); have q75 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q74 :);
                                    have q113 := (fun (q76 : Reidx q65) (q77 : (i : ShelfModel.Sample) → q66 (q76.run i) → q68 (q76.run i) ≃ q68 (q76.run i)) (q78 : Rep q76.stage p q77) => have q82 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ U _ (fun i => q66 (q76.run i)) (@Transfer.Prog.models_empty q76.stage) (Rep.reidx q67 q76) :); have q83 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q66 (q76.run i)) q82
                                    (Rep.reidx q67 q76) :); have q84 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q83 :); have q111 := (fun (q79 : ShelfModel.Sample → Type) (q80 : Rep q76.stage J q79) =>
                                    have q81 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ q79 (@Transfer.Prog.models_empty q76.stage) q80 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i =>
                                    q66 (q76.run i) ≃ q66 (q76.run i)) q81 q84 :); have q86 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q85 :); have q110 := (fun (q87 : Reidx q76.stage) (q88 : (i : ShelfModel.Sample) → q79
                                    (q87.run i) → q66 (q76.run (q87.run i)) ≃ q66 (q76.run (q87.run i))) (q89 : Rep q87.stage c q88) => have q90 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q66 (q76.run (q87.run i)))
                                    (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q67 q76) q87) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q68 (q76.run (q87.run i))) q90 (Rep.reidx
                                    (Rep.reidx q69 q76) q87) :); have q92 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q79 (q87.run i)) q91 (Rep.reidx q80 q87) :); have q93 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q77 (q87.run i)) q92 (@Rep.reidx _ _ _ p q77 q78 q87) :); have q94 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)
                                    (Net U J) _ c _ q88 q93 q89 :); have q95 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q79 (q87.run i)) (@Transfer.Prog.models_empty q87.stage) (Rep.reidx q80 q87) :);
                                    have q96 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q87.stage) (@Transfer.tr_std q87.stage Type Bool) :);
                                    have q97 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q96 (@Transfer.tr_std q87.stage Type Bool) :); have q98 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q97 :); have q99 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool × Bool) q95 q98 :); have q100 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q79 (q87.run i) × Bool × Bool) (@Transfer.Prog.models_empty q87.stage) q100 :);
                                    have q102 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) q90 (@Transfer.Prog.rep_readType _ _ _ _ _
                                    (@Transfer.Prog.models_push _ _ _ q4 _ I _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ I _ _ (@Transfer.Prog.models_empty q87.stage) (Rep.reidx (Rep.reidx q69 q76) q87)) (Rep.reidx
                                    (Rep.reidx q69 q76) q87))) :); have q103 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q102 :); have q104 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q66 (q76.run
                                    (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) (@Transfer.Prog.models_empty q87.stage) q103 :); have q105 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q66
                                    (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i))) q104 q103 :); have q106 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q105 :);
                                    have q107 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => q66 (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) × q68 (q76.run (q87.run i)) ≃ q66 (q76.run (q87.run i)) × q68 (q76.run
                                    (q87.run i)) × q68 (q76.run (q87.run i))) q101 q106 :); have q108 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q107 :); have q109 := (@Transfer.Prog.fits q87.stage
                                    ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) × (ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2)) (fun ρ => ρ.1.1.2 × Bool × Bool → Equiv.Perm
                                    (ρ.1.1.1.1.2 × ρ.1.1.1.2 × ρ.1.1.1.2)) (fun ρ => Std.move ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ : (_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) × (ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2)) (fun ρ =>
                                    ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) (Transfer.Prog.push ((_ : (_ : (_ : PUnit.{1}) × Type) × Type) × Type) (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => Type) q4 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) I) J) p) c)
                                    (Net q42 (Key J)) (fun i => ⟨⟨⟨⟨⟨PUnit.unit, q66 (q76.run (q87.run i))⟩, q68 (q76.run (q87.run i))⟩, q79 (q87.run i)⟩, q77 (q87.run i)⟩, q88 i⟩) q94 q108 :); (Transfer.doneBase q87.stage _ q109 :) :);
                                    (Transfer.discharge _ _ (Net U J) _ _ q86 q110 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q76.stage (Type 1) Type) q111 :) :); (Transfer.discharge _ _ (Net I U) _ _ q75 q113 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q114 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q65 (Type 1) Type) q116 :)
                                  let q145 := HEquiv.eval (ieval p u) j
                                  have q182 := fun (q1 : ShelfModel.Stage) => have q180 := (fun (q2 : ShelfModel.Sample → Type) (q3 : Rep q1 U q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ q2
                                    (@Transfer.Prog.models_empty q1) q3 :); have q178 := (fun (q5 : ShelfModel.Sample → Type) (q6 : Rep q1 I q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5
                                    (@Transfer.Prog.models_empty q1) q6 :); have q11 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ q5 q10 q6 :); have q12 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q11 :);
                                    have q13 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 i ≃ q5 i) q9 q12 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q13 :); have q176 := (fun
                                    (q7 : ShelfModel.Sample → Type) (q8 : Rep q1 J q7) => have q175 := (fun (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → q2 (q15.run i) → q5 (q15.run i) ≃ q5 (q15.run i)) (q17 : Rep q15.stage p q16) =>
                                    have q18 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q8 q15) :); have q19 := (Transfer.Prog.models_push _
                                    (fun ρ => Type) q4 _ U _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage) (Rep.reidx q3 q15) :); have q20 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2
                                    (q15.run i)) q19 (Rep.reidx q3 q15) :); have q21 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 ≃ ρ.2) _ _ q20 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm U) _ (fun i => q2
                                    (q15.run i) ≃ q2 (q15.run i)) q18 q21 :); have q23 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q22 :); have q174 := (fun (q24 : Reidx q15.stage) (q25 : (i : ShelfModel.Sample) → q7
                                    (q15.run (q24.run i)) → q2 (q15.run (q24.run i)) ≃ q2 (q15.run (q24.run i))) (q26 : Rep q24.stage c q25) => have q172 := (fun (q27 : Reidx q24.stage) (q28 : (i : ShelfModel.Sample) → q7 (q15.run (q24.run
                                    (q27.run i)))) (q29 : Rep q27.stage s q28) => have q170 := (fun (q30 : ShelfModel.Sample → Bool) (q31 : Rep q27.stage b q30) => have q168 := (fun (q32 : Reidx q27.stage)
                                    (q33 : (i : ShelfModel.Sample) → q2 (q15.run (q24.run (q27.run (q32.run i))))) (q34 : Rep q32.stage u q33) => have q35 := (Rep.reidx (Rep.reidx (Rep.reidx (Rep.reidx q6 q15) q24) q27) q32 :);
                                    have q167 := (fun (q36 : Reidx q32.stage) (q37 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run (q32.run (q36.run i)))))) (q38 : Rep q36.stage i q37) => have q119 := (Rep.reidx
                                    (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p _ (@Rep.reidx _ _ _ p q16 q17 q24) q27) q32) q36 :); have q165 := (fun (q39 : Reidx q36.stage) (q40 : (i : ShelfModel.Sample) → q5 (q15.run (q24.run (q27.run
                                    (q32.run (q36.run (q39.run i))))))) (q41 : Rep q39.stage j q40) => have q47 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ U _ (fun i => q2 (q15.run (q24.run (q27.run (q32.run (q36.run
                                    (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _ (@Rep.reidx _ q4 _ U _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q15) q24) q27) q32) q36) q39) :);
                                    have q48 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) (@Rep.reidx _ q4 _ I _
                                    (@Rep.reidx _ q4 _ I _ q35 q36) q39) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q48 (Rep.reidx
                                    (@Rep.reidx _ q4 _ I _ q35 q36) q39) :); have q50 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q49 :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q51 _ (fun i => q5
                                    (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q47 q50 :); have q53 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q42 _ (fun i => q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) q53 :); have q55 := (Transfer.Prog.models_push _ (fun ρ =>
                                    Type) q4 _ q42 _ (fun i => q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run
                                    (q36.run (q39.run i))))))) q54 q53 :); have q56 := (Rep.reidx (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (@Rep.reidx _ q4 _ J _ (Rep.reidx (Rep.reidx q8 q15) q24) q27) q32) q36) q39 :);
                                    have q57 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) (@Transfer.Prog.models_empty q39.stage) q56 :);
                                    have q58 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) (@Transfer.Prog.models_empty q39.stage) (@Transfer.tr_std q39.stage Type Bool) :);
                                    have q59 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ Bit _ (fun i => Bool) q58 (@Transfer.tr_std q39.stage Type Bool) :); have q60 := (Transfer.Prog.rep_readType _ (fun ρ =>
                                    ρ.1.2 × ρ.2) _ _ q59 :); have q61 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q44 _ (fun i => Bool × Bool) q57 q60 :); have q62 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 × ρ.2) _ _ q61 :);
                                    have q63 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (Key J) _ (fun i => q7 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × Bool × Bool)
                                    (@Transfer.Prog.models_empty q39.stage) q62 :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ q43 _ (fun i => q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q63 (@Transfer.Prog.rep_readType _ _ _ _ _ q55) :);
                                    have q120 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ I _ (fun i => q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q47 (Rep.reidx (@Rep.reidx _ q4 _ I _ q35 q36) q39) :);
                                    have q121 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ J _ (fun i => q7 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q120 q56 :); have q122 := (Transfer.Prog.models_push _
                                    (fun ρ => ρ.1.1.2 → ρ.1.2 ≃ ρ.1.2) (Net I U) _ p _ (fun i => q16 (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) q121 (Rep.reidx q119 q39) :); have q123 := (Rep.reidx (@Rep.reidx _ _ _ c _
                                    (@Rep.reidx _ _ _ c _ (@Rep.reidx _ _ _ c q25 q26 q27) q32) q36) q39 :); have q124 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.1.1.1.2 ≃ ρ.1.1.1.2) (Net U J) _ c _ (fun i => q25 (q27.run (q32.run
                                    (q36.run (q39.run i))))) q122 q123 :); have q125 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q118) _ q124 :); have q126 := (@Transfer.Prog.models_push q39.stage
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) q43) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Type) q4 Transfer.Prog.empty (Key J)) q43) (move p c) (fun i => ⟨⟨PUnit.unit, q7 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q32.run
                                    (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q32.run
                                    (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run
                                    (q32.run (q36.run (q39.run i)))))) (q25 (q27.run (q32.run (q36.run (q39.run i)))))) q64 q125 :); have q127 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) J _ s _ (fun i => q28 (q32.run (q36.run
                                    (q39.run i)))) q61 (@Rep.reidx _ J _ s _ (@Rep.reidx _ J _ s _ (@Rep.reidx _ J _ s q28 q29 q32) q36) q39) :); have q128 := (Rep.reidx (Rep.reidx (Rep.reidx q31 q32) q36) q39 :);
                                    have q129 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) Bit _ (std true) _ (fun i => true) q59 (@Transfer.tr_std q39.stage Bool true) :); have q130 := (Transfer.Prog.models_push _ (fun ρ =>
                                    ρ.1.2) Bit _ b _ (fun i => q30 (q32.run (q36.run (q39.run i)))) q129 q128 :); have q131 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 Bit Bit (std true) b) _ q130 :);
                                    have q132 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q44 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) J
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty J) q44) s) (ipair (std true) b) (fun i => ⟨⟨⟨PUnit.unit, q7 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, Bool × Bool⟩, q28 (q32.run (q36.run (q39.run i)))⟩) (fun i => (true, q30 (q32.run (q36.run (q39.run i))))) q127 q131 :);
                                    have q133 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 J q44 s (ipair (std true) b)) _ q132 :); have q134 := (@Transfer.Prog.models_push q39.stage
                                    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 → ρ.2)) (fun ρ => ρ.1.1.2) (Key J) (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 → ρ.2) (Arr (Key J) q43)
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty (Key J)) q43) (move p c)) q45 (fun i => ⟨⟨⟨PUnit.unit, q7 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × Bool × Bool⟩, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run
                                    (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) ≃ q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run
                                    (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) (q25 (q27.run (q32.run (q36.run (q39.run i)))))⟩)
                                    (fun i => (q28 (q32.run (q36.run (q39.run i))), true, q30 (q32.run (q36.run (q39.run i))))) q126 q133 :); have q135 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 (Key J) q43
                                    (move p c) q45) _ q134 :); have q136 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q42 q42) (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                                    (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty q42) q42) q46 (fun i => ⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩) (fun i => Std.move (q16 (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) (q25
                                    (q27.run (q32.run (q36.run (q39.run i))))) (q28 (q32.run (q36.run (q39.run i))), true, q30 (q32.run (q36.run (q39.run i))))) q55 q135 :); have q137 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ i _
                                    (fun i => q37 (q39.run i)) q49 (@Rep.reidx _ I _ i q37 q38 q39) :); have q138 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) I _ j _ q40 q137 q41 :); have q139 := (Transfer.Prog.rep_read _ _ _ _ _
                                    (@ipair._proof_1 I I i j) _ q138 :); have q140 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2) U _ u _ (fun i => q33 (q36.run (q39.run i))) q52 (@Rep.reidx _ U _ u _
                                    (@Rep.reidx _ U _ u q33 q34 q36) q39) :); have q141 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51 (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) u)
                                    (ipair i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run
                                    (q32.run (q36.run (q39.run i))))))⟩, q33 (q36.run (q39.run i))⟩) (fun i => (q37 (q39.run i), q40 i)) q140 q139 :); have q142 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q51 u
                                    (ipair i j)) _ q141 :); have q143 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) q42 (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv q42 q42) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                                    Type) q4 Transfer.Prog.empty q42) q42) q46) (point u i j) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run
                                    (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q2 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run
                                    (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, Std.move (q16 (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) (q25 (q27.run (q32.run (q36.run (q39.run i)))))
                                    (q28 (q32.run (q36.run (q39.run i))), true, q30 (q32.run (q36.run (q39.run i))))⟩) (fun i => (q33 (q36.run (q39.run i)), q37 (q39.run i), q40 i)) q136 q142 :);
                                    have q144 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 q42 q42 q46 (point u i j)) _ q143 :); have q146 := (Transfer.Prog.models_push _ (fun ρ => Type) q4 _ (HPerm I) _ (fun i => q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) ≃ q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))) q47 (@Transfer.Prog.rep_readType _ _ _ _ _ q49) :);
                                    have q147 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) (Arr U (HPerm I)) _ p _ (fun i => q16 (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) q146 (Rep.reidx q119 q39) :);
                                    have q148 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) U _ u _ (fun i => q33 (q36.run (q39.run i))) q147 (Rep.reidx (@Rep.reidx _ U _ u q33 q34 q36) q39) :);
                                    have q149 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 U (HPerm I) p u) _ q148 :); have q150 := (@Transfer.Prog.models_push q39.stage ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                    (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) (ieval p u) (fun i => ⟨⟨PUnit.unit, q5 (q15.run
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩) (fun i => q16 (q24.run (q27.run (q32.run (q36.run (q39.run i))))) (q33 (q36.run
                                    (q39.run i)))) q49 q149 :); have q151 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ j _ q40 q150 q41 :); have q152 := (Transfer.Prog.rep_read _ _ _ _ _ (@HEquiv.eval._proof_1 I I
                                    (ieval p u) j) _ q151 :); have q153 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                                    ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty I) I) i) q145
                                    (fun i => ⟨⟨⟨PUnit.unit, q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q37 (q39.run i)⟩) (fun i => DFunLike.coe (q16
                                    (q24.run (q27.run (q32.run (q36.run (q39.run i))))) (q33 (q36.run (q39.run i)))) (q40 i)) q137 q152 :); have q154 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 I I i q145) _ q153 :);
                                    have q155 := (@Transfer.Prog.models_push q39.stage ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) q51 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q4 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q4 Transfer.Prog.empty U) q51) u) (ipair i q145) (fun i => ⟨⟨⟨PUnit.unit, q2 (q15.run (q24.run
                                    (q27.run (q32.run (q36.run (q39.run i))))))⟩, q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i)))))) × q5 (q15.run (q24.run (q27.run (q32.run (q36.run (q39.run i))))))⟩, q33 (q36.run
                                    (q39.run i))⟩) (fun i => (q37 (q39.run i), DFunLike.coe (q16 (q24.run (q27.run (q32.run (q36.run (q39.run i))))) (q33 (q36.run (q39.run i)))) (q40 i))) q140 q154 :);
                                    have q156 := (Transfer.Prog.rep_read _ _ _ _ _ (@ipair._proof_1 U q51 u (ipair i q145)) _ q155 :); have q157 := (Transfer.tr_eq _ _ (HEquiv.eval q46 (point u i j)) (point u i q145) _ _ q144 q156 :);
                                    have q163 := (fun (q158 : ShelfModel.Sample) => let q159 := (q32.run (q36.run (q39.run q158)) :); let q160 := (q24.run (q27.run q159) :); let q161 := (q15.run q160 :); (@q0 (q2 q161) (q5 q161) (q7 q161)
                                    (q16 q160) (q25 (q27.run q159)) (q28 q159) (q30 q159) (q33 (q36.run (q39.run q158))) (q37 (q39.run q158)) (q40 q158) :) :); (Transfer.doneBase q39.stage _ (Transfer.finish _ _ q157 q163) :) :);
                                    (Transfer.discharge _ _ _ _ _ (@Rep.reidx _ q4 _ I _ q35 q36) q165 :) :); (Transfer.discharge _ _ _ _ _ q35 q167 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx
                                    (Rep.reidx q3 q15) q24) q27) q168 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q27.stage Type Bool) q170 :) :); (Transfer.discharge _ _ _ _ _ (Rep.reidx (Rep.reidx q8 q15) q24) q172 :) :);
                                    (Transfer.discharge _ _ (Net U J) _ _ q23 q174 :) :); (Transfer.discharge _ _ (Net I U) _ _ q14 q175 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q176 :) :);
                                    (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q178 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) Type) q180 :)
                                  exact Transfer.doneClose _ _ q182); rename_i qc5 qc4 qc3 qc2 qc1 qc0; clear U I J qc5 qc4 qc3 qc2 qc1 qc0 F p c l cost s trip u i j A B b; intro U I J p c s b u i j); rfl
  rw [A,B,C,C,Flag.d_comm (F (point u j i))]
  ring

set_option maxHeartbeats 4000000 in
/-- To move last location independently of cloud value, change cloud
then change back. -/
theorem leak :
    ravg (fun u => ravg fun i => edge p (fun j => F (point u i j))) ≤
      6 * air F + 4 * turn F p := by
  unfold edge air variance turn
  rw [ravg_first (l := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_2) (legal_auto I J_2)) (plot_proof fun i =>
                            ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_3 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app
    (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)))))) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app
    (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2))
    (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
    (fun ρ => Type) (GermKit.U.standard Type)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
       (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Plot.app (legal_ieval_const p J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) ‹Plot x_3›)))))))))) _,ravg_blocks (l := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Scale.legal_pow 2 J_3) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_3) (legal_auto V J_3)) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_3) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))))))) (Plot.app (l J_3) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2)
    (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U)
       (I ×ᵢ I)) J_3) ‹Plot x_3›) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))))))))) (fun i j v u =>
    (F (point v i j)).d (F (point u i j)) ^ 2)]
  (suffices q0 : ∀ (i : NSA.Obj.El U), (ravg fun a => ravg fun b => ravg fun i_1 => Flag.d ((fun j => F (point a b j)) i_1) ((fun j => F (point a b j)) (HEquiv.eval (ieval p i) i_1)) ^ 2) ≤ (6 * ravg fun d => ravg fun a => ravg fun b =>
     Flag.d (F (point i a b)) (F (point d a b)) ^ 2) + 4 * ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      let q47 := ProdObj I I
      have q50 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q51 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) q47
      let q58 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
      let q82 := Space.witness q4
      have q85 := @instHFiniteOfTestable _ qi3
      have q89 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q87 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El U) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q13.obj) =>
        qi3) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi3) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi3 :);
        have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi4) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q13.obj) => qi4) q25 :);
        have q84 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q27 :);
        have q33 := (plot_proof (fun (q32 : NSA.Obj.El q27.obj) => qi3) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q27) q31) (fun (q32 : NSA.Obj.El q27.obj) => qi3) q33 :); have q36 := (fun
        (q35 : NSA.Obj.El q27.obj) => @instHFiniteOfTestable _ qi3 :); have q37 := (@Plot.app _ _ _ _ _ _ _ _ q34 q36 (plot_proof q36) :); have q39 := (plot_proof (fun (q38 : NSA.Obj.El q27.obj) => qi4) :);
        have q40 := (@Plot.app _ _ _ _ _ _ _ _ q37 (fun (q38 : NSA.Obj.El q27.obj) => qi4) q39 :); have q81 := (fun (q41 : Probe) (q42 : NSA.Obj.El (Arr q41.obj q27.obj)) (q43 : NSA.Obj.El q41.obj → NSA.Obj.El I) (q44 : Plot q43) =>
        have q45 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q41 :); have q49 := (fun (q46 : NSA.Obj.El q41.obj) => @ipair._proof_1 U q47 (q15 (ieval q28 (ieval q42 q46))) (ipair (q29 (ieval q42 q46)) (q43 q46)) :);
        have q52 := (Plot.app (@legal_ieval_const q41.obj q27.obj q42 q41) (plot_id q41) :); have q53 := (Plot.app (@legal_ieval_const q27.obj q13.obj q28 q41) q52 :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
        (@legal_auto _ _ _ q50 q51 q41) (Plot.app (Plot.asLegal q16 q41) q53) :); have q57 := (fun (q55 : NSA.Obj.El q41.obj) => @ipair._proof_1 I I (q29 (ieval q42 q55)) (q43 q55) :); have q59 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
        (@legal_auto _ _ _ q50 q58 q41) (Plot.app (Plot.asLegal q30 q41) q52) :); have q60 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q59 q44 :); have q61 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q29
        (ieval q42 i)) (q43 i)) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q60) :); have q62 := (@Plot.app _ _ _ _ _ _ _ _ (l q41) (fun i => point (q15 (ieval q28 (ieval q42 i))) (q29 (ieval q42 i)) (q43 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q61) :); have q63 := (Plot.app (Plot.app (@Flag.legal_d G kx C q41) q45) q62 :); have q66 := (fun (q64 : NSA.Obj.El q41.obj) => @ipair._proof_1 U q47 (q15 (ieval q28 (ieval q42 q64))) (ipair
        (q29 (ieval q42 q64)) (HEquiv.eval (ieval p (q2 (ieval q14 (ieval q28 (ieval q42 q64))))) (q43 q64))) :); have q69 := (fun (q67 : NSA.Obj.El q41.obj) => @ipair._proof_1 I I (q29 (ieval q42 q67)) (HEquiv.eval (ieval p (q2 (ieval q14
        (ieval q28 (ieval q42 q67))))) (q43 q67)) :); have q72 := (fun (q70 : NSA.Obj.El q41.obj) => @HEquiv.eval._proof_1 I I (ieval p (q2 (ieval q14 (ieval q28 (ieval q42 q70))))) (q43 q70) :); have q73 := (Plot.app
        (@legal_ieval_const q13.obj q1.obj q14 q41) q53 :); have q74 := (Plot.app (@legal_ieval_const U (HPerm I) p q41) (Plot.app (Plot.asLegal q3 q41) q73) :); have q75 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2)
        (@legal_auto _ _ _ q50 q58 q41) q74 :); have q76 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q75 q44 :); have q77 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p (q2 (ieval q14 (ieval q28
        (ieval q42 i))))) (q43 i)) q59 (@Transfer.Prog.plot_read _ _ _ _ _ _ q72 q76) :); have q78 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q29 (ieval q42 i)) (HEquiv.eval (ieval p (q2 (ieval q14 (ieval q28
        (ieval q42 i))))) (q43 i))) q54 (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q77) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (l q41) (fun i => point (q15 (ieval q28 (ieval q42 i))) (q29 (ieval q42 i)) (HEquiv.eval (ieval p (q2
        (ieval q14 (ieval q28 (ieval q42 i))))) (q43 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q78) :); (Plot.app (@Scale.legal_pow G 2 q41) (Plot.app q63 q79) :) :); have q83 := (@plot_fun q27 (fun i => NSA.Obj.El I) (fun i x =>
        Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (point (q15 (ieval q28 i)) (q29 i) i_1)) (F (point (q15 (ieval q28 i)) (q29 i) (HEquiv.eval
        (ieval p (q2 (ieval q14 (ieval q28 i)))) i_1))) ^ 2) q81 :); (Plot.app q40 q83 :) :); have q86 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => ravg fun i_1 => Flag.d (F (point (q15 i) b i_1)) (F (point (q15 i) b (HEquiv.eval (ieval p (q2 (ieval q14 i))) i_1))) ^ 2) q84 :); (Plot.app q26 q86 :) :);
        have q88 := (@plot_fun q1 (fun i => NSA.Obj.El U) (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn U) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i a => ravg fun b => ravg fun i_1 => Flag.d (F
        (point a b i_1)) (F (point a b (HEquiv.eval (ieval p (q2 i)) i_1))) ^ 2) q87 :); (Plot.app q12 q88 :)
      have q90 := @instHFiniteOfTestable _ qi1
      have q91 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q82 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun a => ravg fun b => ravg fun i_1 => Flag.d (F (point a b i_1)) (F
        (point a b (HEquiv.eval (ieval p i) i_1))) ^ 2) q89
      let q92 := HDist.measure (HDist.unif U)
      have q93 := @HMeasure.slim_of_testable _ q92 qi1
      have q94 := @instModMassMeasure U G (HDist.unif U)
      have q95 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q92) (fun i => ravg fun a => ravg fun b => ravg fun i_1 => Flag.d (F (point a b i_1)) (F (point a b (HEquiv.eval (ieval p i) i_1))) ^ 2) q91
      have q170 := fun (q96 : Probe) (q97 : NSA.Obj.El q96.obj → NSA.Obj.El U) (q98 : Plot q97) => have q99 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q96 :); have q101 := (plot_proof (fun
        (q100 : NSA.Obj.El q96.obj) => qi1) :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q96) q99) (fun (q100 : NSA.Obj.El q96.obj) => qi1) q101 :); have q104 := (plot_proof (fun (q103 : NSA.Obj.El q96.obj) =>
        q90) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun (q103 : NSA.Obj.El q96.obj) => q90) q104 :); have q107 := (plot_proof (fun (q106 : NSA.Obj.El q96.obj) => qi2) :); have q108 := (@Plot.app _ _ _ _ _ _ _ _ q105 (fun
        (q106 : NSA.Obj.El q96.obj) => qi2) q107 :); have q168 := (fun (q109 : Probe) (q110 : NSA.Obj.El (Arr q109.obj q96.obj)) (q111 : NSA.Obj.El q109.obj → NSA.Obj.El U) (q112 : Plot q111) => have q113 := (@legal_auto _ _ _
        (NSA.instAllLegalEl (GermKit.U.standard Type)) I q109 :); have q115 := (plot_proof (fun (q114 : NSA.Obj.El q109.obj) => qi3) :); have q116 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q109) q113) (fun
        (q114 : NSA.Obj.El q109.obj) => qi3) q115 :); have q118 := (plot_proof (fun (q117 : NSA.Obj.El q109.obj) => q85) :); have q119 := (@Plot.app _ _ _ _ _ _ _ _ q116 (fun (q117 : NSA.Obj.El q109.obj) => q85) q118 :);
        have q121 := (plot_proof (fun (q120 : NSA.Obj.El q109.obj) => qi4) :); have q122 := (@Plot.app _ _ _ _ _ _ _ _ q119 (fun (q120 : NSA.Obj.El q109.obj) => qi4) q121 :); have q166 := (fun (q123 : Probe) (q124 : NSA.Obj.El
        (Arr q123.obj q109.obj)) (q125 : NSA.Obj.El q123.obj → NSA.Obj.El I) (q126 : Plot q125) => have q127 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q123 :); have q129 := (plot_proof (fun
        (q128 : NSA.Obj.El q123.obj) => qi3) :); have q130 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q123) q127) (fun (q128 : NSA.Obj.El q123.obj) => qi3) q129 :); have q132 := (plot_proof (fun
        (q131 : NSA.Obj.El q123.obj) => q85) :); have q133 := (@Plot.app _ _ _ _ _ _ _ _ q130 (fun (q131 : NSA.Obj.El q123.obj) => q85) q132 :); have q135 := (plot_proof (fun (q134 : NSA.Obj.El q123.obj) => qi4) :);
        have q136 := (@Plot.app _ _ _ _ _ _ _ _ q133 (fun (q134 : NSA.Obj.El q123.obj) => qi4) q135 :); have q164 := (fun (q137 : Probe) (q138 : NSA.Obj.El (Arr q137.obj q123.obj)) (q139 : NSA.Obj.El q137.obj → NSA.Obj.El I)
        (q140 : Plot q139) => have q141 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q137 :); have q144 := (fun (q142 : NSA.Obj.El q137.obj) => @ipair._proof_1 U q47 (q97 (ieval q110 (ieval q124 (ieval q138 q142)))) (ipair (q125
        (ieval q138 q142)) (q139 q142)) :); have q145 := (Plot.app (@legal_ieval_const q137.obj q123.obj q138 q137) (plot_id q137) :); have q146 := (Plot.app (@legal_ieval_const q123.obj q109.obj q124 q137) q145 :); have q147 := (Plot.app
        (@legal_ieval_const q109.obj q96.obj q110 q137) q146 :); have q148 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q50 q51 q137) (Plot.app (Plot.asLegal q98 q137) q147) :); have q151 := (fun
        (q149 : NSA.Obj.El q137.obj) => @ipair._proof_1 I I (q125 (ieval q138 q149)) (q139 q149) :); have q152 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q50 q58 q137) (Plot.app (Plot.asLegal q126 q137) q145) :);
        have q153 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q152 q140 :); have q154 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q125 (ieval q138 i)) (q139 i)) q148
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q151 q153) :); have q155 := (@Plot.app _ _ _ _ _ _ _ _ (l q137) (fun i => point (q97 (ieval q110 (ieval q124 (ieval q138 i)))) (q125 (ieval q138 i)) (q139 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q144 q154) :); have q156 := (Plot.app (Plot.app (@Flag.legal_d G kx C q137) q141) q155 :); have q159 := (fun (q157 : NSA.Obj.El q137.obj) => @ipair._proof_1 U q47 (q111 (ieval q124
        (ieval q138 q157))) (ipair (q125 (ieval q138 q157)) (q139 q157)) :); have q160 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q50 q51 q137) (Plot.app (Plot.asLegal q112 q137) q146) :);
        have q161 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q125 (ieval q138 i)) (q139 i)) q160 (@Transfer.Prog.plot_read _ _ _ _ _ _ q151 q153) :); have q162 := (@Plot.app _ _ _ _ _ _ _ _ (l q137) (fun i =>
        point (q111 (ieval q124 (ieval q138 i))) (q125 (ieval q138 i)) (q139 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q159 q161) :); (Plot.app (@Scale.legal_pow G 2 q137) (Plot.app q156 q162) :) :); have q165 := (@plot_fun q123 (fun i =>
        NSA.Obj.El I) (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i b => Flag.d (F (point (q97 (ieval q110 (ieval q124 i))) (q125 i) b)) (F (point (q111
        (ieval q124 i)) (q125 i) b)) ^ 2) q164 :); (Plot.app q136 q165 :) :); have q167 := (@plot_fun q109 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i a => ravg fun b => Flag.d (F (point (q97 (ieval q110 i)) a b)) (F (point (q111 i) a b)) ^ 2) q166 :); (Plot.app q122 q167 :) :); have q169 := (@plot_fun q96 (fun i => NSA.Obj.El U)
        (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn U) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i d => ravg fun a => ravg fun b => Flag.d (F (point (q97 i) a b)) (F (point d a b)) ^ 2) q168 :);
        (Plot.app q108 q169 :)
      have q171 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q82 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun d => ravg fun a => ravg fun b => Flag.d (F (point i a b)) (F
        (point d a b)) ^ 2) q170
      have q172 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q92) (fun i => ravg fun d => ravg fun a => ravg fun b => Flag.d (F (point i a b)) (F (point d a b)) ^ 2) q171
      have q173 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
      have q240 := fun (q174 : Probe) (q175 : NSA.Obj.El q174.obj → NSA.Obj.El U) (q176 : Plot q175) => have q177 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q174 :); have q179 := (plot_proof (fun
        (q178 : NSA.Obj.El q174.obj) => qi3) :); have q180 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q174) q177) (fun (q178 : NSA.Obj.El q174.obj) => qi3) q179 :); have q182 := (plot_proof (fun
        (q181 : NSA.Obj.El q174.obj) => q85) :); have q183 := (@Plot.app _ _ _ _ _ _ _ _ q180 (fun (q181 : NSA.Obj.El q174.obj) => q85) q182 :); have q185 := (plot_proof (fun (q184 : NSA.Obj.El q174.obj) => qi4) :);
        have q186 := (@Plot.app _ _ _ _ _ _ _ _ q183 (fun (q184 : NSA.Obj.El q174.obj) => qi4) q185 :); have q238 := (fun (q187 : Probe) (q188 : NSA.Obj.El (Arr q187.obj q174.obj)) (q189 : NSA.Obj.El q187.obj → NSA.Obj.El I)
        (q190 : Plot q189) => have q191 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q187 :); have q193 := (plot_proof (fun (q192 : NSA.Obj.El q187.obj) => qi3) :); have q194 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q187) q191) (fun (q192 : NSA.Obj.El q187.obj) => qi3) q193 :); have q196 := (plot_proof (fun (q195 : NSA.Obj.El q187.obj) => q85) :); have q197 := (@Plot.app _ _ _ _ _ _ _ _ q194 (fun
        (q195 : NSA.Obj.El q187.obj) => q85) q196 :); have q199 := (plot_proof (fun (q198 : NSA.Obj.El q187.obj) => qi4) :); have q200 := (@Plot.app _ _ _ _ _ _ _ _ q197 (fun (q198 : NSA.Obj.El q187.obj) => qi4) q199 :); have q236 := (fun
        (q201 : Probe) (q202 : NSA.Obj.El (Arr q201.obj q187.obj)) (q203 : NSA.Obj.El q201.obj → NSA.Obj.El I) (q204 : Plot q203) => have q205 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q201 :); have q208 := (fun
        (q206 : NSA.Obj.El q201.obj) => @ipair._proof_1 U q47 (q175 (ieval q188 (ieval q202 q206))) (ipair (q189 (ieval q202 q206)) (q203 q206)) :); have q209 := (Plot.app (@legal_ieval_const q201.obj q187.obj q202 q201) (plot_id q201) :);
        have q210 := (Plot.app (@legal_ieval_const q187.obj q174.obj q188 q201) q209 :); have q211 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q50 q51 q201) (Plot.app (Plot.asLegal q176 q201) q210) :);
        have q214 := (fun (q212 : NSA.Obj.El q201.obj) => @ipair._proof_1 I I (q189 (ieval q202 q212)) (q203 q212) :); have q215 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q50 q58 q201) (Plot.app
        (Plot.asLegal q190 q201) q209) :); have q216 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q215 q204 :); have q217 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q189 (ieval q202 i)) (q203 i)) q211
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q214 q216) :); have q218 := (@Plot.app _ _ _ _ _ _ _ _ (l q201) (fun i => point (q175 (ieval q188 (ieval q202 i))) (q189 (ieval q202 i)) (q203 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q208 q217) :); have q219 := (Plot.app (Plot.app (@Flag.legal_d G kx C q201) q205) q218 :); have q222 := (fun (q220 : NSA.Obj.El q201.obj) => @ipair._proof_1 U q47 (q175 (ieval q188
        (ieval q202 q220))) (ipair (q189 (ieval q202 q220)) (HEquiv.eval (ieval p (q175 (ieval q188 (ieval q202 q220)))) (q203 q220))) :); have q225 := (fun (q223 : NSA.Obj.El q201.obj) => @ipair._proof_1 I I (q189 (ieval q202 q223))
        (HEquiv.eval (ieval p (q175 (ieval q188 (ieval q202 q223)))) (q203 q223)) :); have q228 := (fun (q226 : NSA.Obj.El q201.obj) => @HEquiv.eval._proof_1 I I (ieval p (q175 (ieval q188 (ieval q202 q226)))) (q203 q226) :);
        have q229 := (Plot.app (@legal_ieval_const U (HPerm I) p q201) (Plot.app (Plot.asLegal q176 q201) q210) :); have q230 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) (@legal_auto _ _ _ q50 q58 q201) q229 :);
        have q231 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q230 q204 :); have q232 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p (q175 (ieval q188 (ieval q202 i)))) (q203 i)) q215
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q228 q231) :); have q233 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q189 (ieval q202 i)) (HEquiv.eval (ieval p (q175 (ieval q188 (ieval q202 i)))) (q203 i))) q211
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q225 q232) :); have q234 := (@Plot.app _ _ _ _ _ _ _ _ (l q201) (fun i => point (q175 (ieval q188 (ieval q202 i))) (q189 (ieval q202 i)) (HEquiv.eval (ieval p (q175 (ieval q188 (ieval q202 i))))
        (q203 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q222 q233) :); (Plot.app (@Scale.legal_pow G 2 q201) (Plot.app q219 q234) :) :); have q237 := (@plot_fun q187 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q82 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q175 (ieval q188 i)) (q189 i) j)) (F (point (q175 (ieval q188 i)) (q189 i) (HEquiv.eval (ieval p (q175
        (ieval q188 i))) j))) ^ 2) q236 :); (Plot.app q200 q237 :) :); have q239 := (@plot_fun q174 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q82 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
        Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q175 i) i_1 j)) (F (point (q175 i) i_1 (HEquiv.eval (ieval p (q175 i)) j))) ^ 2) q238 :); (Plot.app q186 q239 :)
      have q241 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q82 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1
        (HEquiv.eval (ieval p i) j))) ^ 2) q240
      have q242 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q92) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2) q241
      have q243 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q244 := Sums.add _ (Sums.mul_left _ 6 q172) (Sums.mul_left _ 4 q242)
      have q245 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q93 q94 _ (@instSupportSupp U q92)
      have q246 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q95 q244 True.intro q0)); intro v
  rw [ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i =>
                            instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2))
    (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
    (plot_id J_2)))) ‹Plot x_2›)))))) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app
    (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2)
    (Plot.app (legal_ieval_const r_1 J_2)
       (plot_id J_2)))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) × ρ.1.1.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2)) (fun ρ => ρ.1.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) (ieval p v)) J_2) ‹Plot x_2›)))))))))) _,ravg_swap (hf := by exact fun I_1 => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_ravg J_1) (legal_auto I J_1)) (plot_proof fun i => ‹Testable I›)) (plot_proof fun i => instHFiniteOfTestable)) (plot_proof fun i => ‹Nonempty (NSA.Obj.El I)›)) (plot_fun fun J_2 r_1 x_2 a => Plot.app (Scale.legal_pow 2 J_2) (Plot.app (Plot.app (Plot.app (Flag.legal_d J_2) (legal_auto V J_2)) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) v) J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))))) (Plot.app (l J_2) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J_2) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
      (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
      (GermKit.U.standard Type) Transfer.Prog.empty I) I) J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))) ‹Plot x_2›)))))))) (fun u i => ravg fun j =>
    (F (point v i j)).d (F (point u i j)) ^ 2)]
  (suffices q0 : ∀ (i : NSA.Obj.El I), (ravg fun i_1 => ravg fun i_2 => Flag.d ((fun j => F (point i_1 i j)) i_2) ((fun j => F (point i_1 i j)) (HEquiv.eval (ieval p v) i_2)) ^ 2) ≤ (6 * ravg fun i_1 => ravg fun j => Flag.d (F
     (point v i j)) (F (point i_1 i j)) ^ 2) + 4 * ravg fun j => Flag.d (F (point v i j)) (F (point v i (HEquiv.eval (ieval p v) j))) ^ 2 from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      let q33 := ProdObj I I
      have q36 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q37 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) q33
      let q43 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
      let q51 := ieval p v
      have q59 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      let q60 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q43 q51
      let q67 := Space.witness q4
      have q70 := @instHFiniteOfTestable _ qi3
      have q72 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
        (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi1)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi1 :); have q11 := (plot_proof (fun
        (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q69 := (fun (q13 : Probe) (q14 : NSA.Obj.El
        (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El U) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (plot_proof (fun (q18 : NSA.Obj.El q13.obj) =>
        qi3) :); have q20 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q13) q17) (fun (q18 : NSA.Obj.El q13.obj) => qi3) q19 :); have q22 := (fun (q21 : NSA.Obj.El q13.obj) => @instHFiniteOfTestable _ qi3 :);
        have q23 := (@Plot.app _ _ _ _ _ _ _ _ q20 q22 (plot_proof q22) :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q13.obj) => qi4) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q13.obj) => qi4) q25 :);
        have q66 := (fun (q27 : Probe) (q28 : NSA.Obj.El (Arr q27.obj q13.obj)) (q29 : NSA.Obj.El q27.obj → NSA.Obj.El I) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q27 :); have q35 := (fun
        (q32 : NSA.Obj.El q27.obj) => @ipair._proof_1 U q33 (q15 (ieval q28 q32)) (ipair (q2 (ieval q14 (ieval q28 q32))) (q29 q32)) :); have q38 := (Plot.app (@legal_ieval_const q27.obj q13.obj q28 q27) (plot_id q27) :);
        have q39 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q36 q37 q27) (Plot.app (Plot.asLegal q16 q27) q38) :); have q42 := (fun (q40 : NSA.Obj.El q27.obj) => @ipair._proof_1 I I (q2 (ieval q14 (ieval q28 q40)))
        (q29 q40) :); have q44 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q27) q38 :); have q45 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q36 q43 q27) (Plot.app (Plot.asLegal q3 q27) q44) :);
        have q46 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q45 q30 :); have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q14 (ieval q28 i))) (q29 i)) q39
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q46) :); have q48 := (@Plot.app _ _ _ _ _ _ _ _ (l q27) (fun i => point (q15 (ieval q28 i)) (q2 (ieval q14 (ieval q28 i))) (q29 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q47) :);
        have q49 := (Plot.app (Plot.app (@Flag.legal_d G kx C q27) q31) q48 :); have q53 := (fun (q50 : NSA.Obj.El q27.obj) => @ipair._proof_1 U q33 (q15 (ieval q28 q50)) (ipair (q2 (ieval q14 (ieval q28 q50))) (HEquiv.eval q51
        (q29 q50))) :); have q56 := (fun (q54 : NSA.Obj.El q27.obj) => @ipair._proof_1 I I (q2 (ieval q14 (ieval q28 q54))) (HEquiv.eval q51 (q29 q54)) :); have q58 := (fun (q57 : NSA.Obj.El q27.obj) => @HEquiv.eval._proof_1 I I q51
        (q29 q57) :); have q61 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q59 q60 q27) q30 :); have q62 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval q51 (q29 i)) q45
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q61) :); have q63 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q14 (ieval q28 i))) (HEquiv.eval q51 (q29 i))) q39
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q56 q62) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (l q27) (fun i => point (q15 (ieval q28 i)) (q2 (ieval q14 (ieval q28 i))) (HEquiv.eval q51 (q29 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q63) :); (Plot.app (@Scale.legal_pow G 2 q27) (Plot.app q49 q64) :) :); have q68 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q67 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => Flag.d (F (point (q15 i) (q2 (ieval q14 i)) i_1)) (F (point (q15 i) (q2 (ieval q14 i)) (HEquiv.eval q51 i_1))) ^ 2) q66 :);
        (Plot.app q26 q68 :) :); have q71 := (@plot_fun q1 (fun i => NSA.Obj.El U) (fun i x => Scale.R G) q4 q67 (fun i => instLawElInternalSpaceDyn U) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun i_2 =>
        Flag.d (F (point i_1 (q2 i) i_2)) (F (point i_1 (q2 i) (HEquiv.eval q51 i_2))) ^ 2) q69 :); (Plot.app q12 q71 :)
      have q73 := @instHFiniteOfTestable _ qi1
      have q74 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q67 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (point i_1 i i_2)) (F (point i_1 i
        (HEquiv.eval q51 i_2))) ^ 2) q72
      let q75 := HDist.measure (HDist.unif I)
      have q76 := @HMeasure.slim_of_testable _ q75 qi3
      have q77 := @instModMassMeasure I G (HDist.unif I)
      have q78 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q75) (fun i => ravg fun i_1 => ravg fun i_2 => Flag.d (F (point i_1 i i_2)) (F (point i_1 i (HEquiv.eval q51 i_2))) ^ 2) q74
      have q114 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      let q115 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q37 v
      have q137 := fun (q79 : Probe) (q80 : NSA.Obj.El q79.obj → NSA.Obj.El I) (q81 : Plot q80) => have q82 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q79 :); have q84 := (plot_proof (fun
        (q83 : NSA.Obj.El q79.obj) => qi1) :); have q85 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q79) q82) (fun (q83 : NSA.Obj.El q79.obj) => qi1) q84 :); have q87 := (plot_proof (fun (q86 : NSA.Obj.El q79.obj) => q73) :);
        have q88 := (@Plot.app _ _ _ _ _ _ _ _ q85 (fun (q86 : NSA.Obj.El q79.obj) => q73) q87 :); have q90 := (plot_proof (fun (q89 : NSA.Obj.El q79.obj) => qi2) :); have q91 := (@Plot.app _ _ _ _ _ _ _ _ q88 (fun
        (q89 : NSA.Obj.El q79.obj) => qi2) q90 :); have q135 := (fun (q92 : Probe) (q93 : NSA.Obj.El (Arr q92.obj q79.obj)) (q94 : NSA.Obj.El q92.obj → NSA.Obj.El U) (q95 : Plot q94) => have q96 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q92 :); have q98 := (plot_proof (fun (q97 : NSA.Obj.El q92.obj) => qi3) :); have q99 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q92) q96) (fun (q97 : NSA.Obj.El q92.obj) => qi3) q98 :);
        have q101 := (plot_proof (fun (q100 : NSA.Obj.El q92.obj) => q70) :); have q102 := (@Plot.app _ _ _ _ _ _ _ _ q99 (fun (q100 : NSA.Obj.El q92.obj) => q70) q101 :); have q104 := (plot_proof (fun (q103 : NSA.Obj.El q92.obj) =>
        qi4) :); have q105 := (@Plot.app _ _ _ _ _ _ _ _ q102 (fun (q103 : NSA.Obj.El q92.obj) => qi4) q104 :); have q133 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q92.obj)) (q108 : NSA.Obj.El q106.obj → NSA.Obj.El I)
        (q109 : Plot q108) => have q110 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q106 :); have q113 := (fun (q111 : NSA.Obj.El q106.obj) => @ipair._proof_1 U q33 v (ipair (q80 (ieval q93 (ieval q107 q111))) (q108 q111)) :);
        have q118 := (fun (q116 : NSA.Obj.El q106.obj) => @ipair._proof_1 I I (q80 (ieval q93 (ieval q107 q116))) (q108 q116) :); have q119 := (Plot.app (@legal_ieval_const q106.obj q92.obj q107 q106) (plot_id q106) :);
        have q120 := (Plot.app (@legal_ieval_const q92.obj q79.obj q93 q106) q119 :); have q121 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q36 q43 q106) (Plot.app (Plot.asLegal q81 q106) q120) :);
        have q122 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q121 q109 :); have q123 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q80 (ieval q93 (ieval q107 i))) (q108 i)) (@legal_auto _ _ _ q114 q115 q106)
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q122) :); have q124 := (@Plot.app _ _ _ _ _ _ _ _ (l q106) (fun i => point v (q80 (ieval q93 (ieval q107 i))) (q108 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q113 q123) :);
        have q125 := (Plot.app (Plot.app (@Flag.legal_d G kx C q106) q110) q124 :); have q128 := (fun (q126 : NSA.Obj.El q106.obj) => @ipair._proof_1 U q33 (q94 (ieval q107 q126)) (ipair (q80 (ieval q93 (ieval q107 q126))) (q108 q126)) :);
        have q129 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q36 q37 q106) (Plot.app (Plot.asLegal q95 q106) q119) :); have q130 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q80 (ieval q93
        (ieval q107 i))) (q108 i)) q129 (@Transfer.Prog.plot_read _ _ _ _ _ _ q118 q122) :); have q131 := (@Plot.app _ _ _ _ _ _ _ _ (l q106) (fun i => point (q94 (ieval q107 i)) (q80 (ieval q93 (ieval q107 i))) (q108 i))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q130) :); (Plot.app (@Scale.legal_pow G 2 q106) (Plot.app q125 q131) :) :); have q134 := (@plot_fun q92 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q67 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point v (q80 (ieval q93 i)) j)) (F (point (q94 i) (q80 (ieval q93 i)) j)) ^ 2) q133 :); (Plot.app q105 q134 :) :);
        have q136 := (@plot_fun q79 (fun i => NSA.Obj.El U) (fun i x => Scale.R G) q4 q67 (fun i => instLawElInternalSpaceDyn U) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point v (q80 i) j))
        (F (point i_1 (q80 i) j)) ^ 2) q135 :); (Plot.app q91 q136 :)
      have q138 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q67 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point v i j)) (F
        (point i_1 i j)) ^ 2) q137
      have q139 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q75) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point v i j)) (F (point i_1 i j)) ^ 2) q138
      have q140 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
      have q186 := fun (q141 : Probe) (q142 : NSA.Obj.El q141.obj → NSA.Obj.El I) (q143 : Plot q142) => have q144 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q141 :); have q146 := (plot_proof (fun
        (q145 : NSA.Obj.El q141.obj) => qi3) :); have q147 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q141) q144) (fun (q145 : NSA.Obj.El q141.obj) => qi3) q146 :); have q149 := (plot_proof (fun
        (q148 : NSA.Obj.El q141.obj) => q70) :); have q150 := (@Plot.app _ _ _ _ _ _ _ _ q147 (fun (q148 : NSA.Obj.El q141.obj) => q70) q149 :); have q152 := (plot_proof (fun (q151 : NSA.Obj.El q141.obj) => qi4) :);
        have q153 := (@Plot.app _ _ _ _ _ _ _ _ q150 (fun (q151 : NSA.Obj.El q141.obj) => qi4) q152 :); have q184 := (fun (q154 : Probe) (q155 : NSA.Obj.El (Arr q154.obj q141.obj)) (q156 : NSA.Obj.El q154.obj → NSA.Obj.El I)
        (q157 : Plot q156) => have q158 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q154 :); have q161 := (fun (q159 : NSA.Obj.El q154.obj) => @ipair._proof_1 U q33 v (ipair (q142 (ieval q155 q159)) (q156 q159)) :); have q164 := (fun
        (q162 : NSA.Obj.El q154.obj) => @ipair._proof_1 I I (q142 (ieval q155 q162)) (q156 q162) :); have q165 := (Plot.app (@legal_ieval_const q154.obj q141.obj q155 q154) (plot_id q154) :); have q166 := (Transfer.Prog.plot_push _
        (fun ρ => ρ.1.2) (@legal_auto _ _ _ q36 q43 q154) (Plot.app (Plot.asLegal q143 q154) q165) :); have q167 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q166 q157 :); have q168 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _
        (fun i => ipair (q142 (ieval q155 i)) (q156 i)) (@legal_auto _ _ _ q114 q115 q154) (@Transfer.Prog.plot_read _ _ _ _ _ _ q164 q167) :); have q169 := (@Plot.app _ _ _ _ _ _ _ _ (l q154) (fun i => point v (q142 (ieval q155 i))
        (q156 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q161 q168) :); have q170 := (Plot.app (Plot.app (@Flag.legal_d G kx C q154) q158) q169 :); have q173 := (fun (q171 : NSA.Obj.El q154.obj) => @ipair._proof_1 U q33 v (ipair (q142
        (ieval q155 q171)) (HEquiv.eval q51 (q156 q171))) :); have q176 := (fun (q174 : NSA.Obj.El q154.obj) => @ipair._proof_1 I I (q142 (ieval q155 q174)) (HEquiv.eval q51 (q156 q174)) :); have q178 := (fun (q177 : NSA.Obj.El q154.obj) =>
        @HEquiv.eval._proof_1 I I q51 (q156 q177) :); have q179 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) (@legal_auto _ _ _ q59 q60 q154) q157 :); have q180 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
        HEquiv.eval q51 (q156 i)) q166 (@Transfer.Prog.plot_read _ _ _ _ _ _ q178 q179) :); have q181 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q142 (ieval q155 i)) (HEquiv.eval q51 (q156 i)))
        (@legal_auto _ _ _ q114 q115 q154) (@Transfer.Prog.plot_read _ _ _ _ _ _ q176 q180) :); have q182 := (@Plot.app _ _ _ _ _ _ _ _ (l q154) (fun i => point v (q142 (ieval q155 i)) (HEquiv.eval q51 (q156 i)))
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q173 q181) :); (Plot.app (@Scale.legal_pow G 2 q154) (Plot.app q170 q182) :) :); have q185 := (@plot_fun q141 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q67 (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point v (q142 i) j)) (F (point v (q142 i) (HEquiv.eval q51 j))) ^ 2) q184 :); (Plot.app q153 q185 :)
      have q187 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q67 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => Flag.d (F (point v i j)) (F (point v i
        (HEquiv.eval q51 j))) ^ 2) q186
      have q188 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q75) (fun i => ravg fun j => Flag.d (F (point v i j)) (F (point v i (HEquiv.eval q51 j))) ^ 2) q187
      have q189 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q190 := Sums.add _ (Sums.mul_left _ 6 q139) (Sums.mul_left _ 4 q188)
      have q191 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q76 q77 _ (@instSupportSupp I q75)
      have q192 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q78 q190 True.intro q0)); intro i
  let f u j := F (point u i j)
  let g u j := f u (p v j)
  change ravg (fun u => gap (f u) (g u)) ≤
    6 * ravg (fun u => gap (f v) (f u)) + 4 * gap (f v) (g v)
  (suffices q0 : ∀ (i : NSA.Obj.El U), gap (f i) (g i) ≤ 6 * gap (f v) (f i) + 4 * gap (f v) (g v) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q4 : (Space.{1}) := internalSpace Dyn
      have q18 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
      let q19 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)
      have q24 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
      let q25 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
      let q26 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q25 i
      have q46 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
      have q54 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q1 :); have q8 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_gap G kx C q1) q5) q6) (fun (q7 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q7 : NSA.Obj.El q1.obj) => qi3)) :);
        have q10 := (@Plot.app _ _ _ _ _ _ _ _ q8 (fun (q9 : NSA.Obj.El q1.obj) => qi4) (plot_proof (fun (q9 : NSA.Obj.El q1.obj) => qi4)) :); have q30 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q1.obj))
        (q13 : NSA.Obj.El q11.obj → NSA.Obj.El I) (q14 : Plot q13) => have q17 := (fun (q15 : NSA.Obj.El q11.obj) => @ipair._proof_1 U (ProdObj I I) (q2 (ieval q12 q15)) (ipair i (q13 q15)) :); have q20 := (Plot.app
        (@legal_ieval_const q11.obj q1.obj q12 q11) (plot_id q11) :); have q21 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q18 q19 q11) (Plot.app (Plot.asLegal q3 q11) q20) :); have q23 := (fun
        (q22 : NSA.Obj.El q11.obj) => @ipair._proof_1 I I i (q13 q22) :); have q27 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q24 q26 q11) q14 :); have q28 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _
        (fun i_1 => ipair i (q13 i_1)) q21 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q27) :); (@Plot.app _ _ _ _ _ _ _ _ (l q11) (fun i_1 => point (q2 (ieval q12 i_1)) i (q13 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q17 q28) :) :);
        have q31 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i_1 j => F (point (q2 i_1) i j)) q30 :); have q52 := (fun
        (q32 : Probe) (q33 : NSA.Obj.El (Arr q32.obj q1.obj)) (q34 : NSA.Obj.El q32.obj → NSA.Obj.El I) (q35 : Plot q34) => have q38 := (fun (q36 : NSA.Obj.El q32.obj) => @ipair._proof_1 U (ProdObj I I) (q2 (ieval q33 q36)) (ipair i
        (HEquiv.eval (ieval p v) (q34 q36))) :); have q39 := (Plot.app (@legal_ieval_const q32.obj q1.obj q33 q32) (plot_id q32) :); have q40 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q18 q19 q32) (Plot.app
        (Plot.asLegal q3 q32) q39) :); have q43 := (fun (q41 : NSA.Obj.El q32.obj) => @ipair._proof_1 I I i (HEquiv.eval (ieval p v) (q34 q41)) :); have q45 := (fun (q44 : NSA.Obj.El q32.obj) => @HEquiv.eval._proof_1 I I (ieval p v)
        (q34 q44) :); have q47 := (@legal_auto _ _ _ q46 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q25 (ieval p v)) q32 :); have q48 := (Transfer.Prog.plot_push _ (fun ρ =>
        ρ.1.1.2) q47 q35 :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p v) (q34 i)) (@legal_auto _ _ _ q24 q26 q32) (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q48) :);
        have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (HEquiv.eval (ieval p v) (q34 i_1))) q40 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q49) :); (@Plot.app _ _ _ _ _ _ _ _ (l q32) (fun i_1 => point (q2
        (ieval q33 i_1)) i (HEquiv.eval (ieval p v) (q34 i_1))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q50) :) :); have q53 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i =>
        instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => f (q2 i) (HEquiv.eval (ieval p v) j)) q52 :); (Plot.app (Plot.app q10 q31) q53 :)
      have q55 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gap (f i) (g i)) q54
      have q56 := @instHFiniteOfTestable _ qi1
      let q57 := HDist.measure (HDist.unif U)
      have q58 := @HMeasure.slim_of_testable _ q57 qi1
      have q59 := @instModMassMeasure U G (HDist.unif U)
      have q60 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q57) (fun i => gap (f i) (g i)) q55
      have q104 := fun (q61 : Probe) (q62 : NSA.Obj.El q61.obj → NSA.Obj.El U) (q63 : Plot q62) => have q64 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q61 :); have q65 := (@legal_auto _ _ _ (NSA.instAllLegalEl
        (GermKit.U.standard Type)) I q61 :); have q66 := (Plot.app (Plot.app (@legal_gap G kx C q61) q64) q65 :); have q68 := (plot_proof (fun (q67 : NSA.Obj.El q61.obj) => qi3) :); have q69 := (@Plot.app _ _ _ _ _ _ _ _ q66 (fun
        (q67 : NSA.Obj.El q61.obj) => qi3) q68 :); have q71 := (plot_proof (fun (q70 : NSA.Obj.El q61.obj) => qi4) :); have q72 := (@Plot.app _ _ _ _ _ _ _ _ q69 (fun (q70 : NSA.Obj.El q61.obj) => qi4) q71 :); have q86 := (fun (q73 : Probe)
        (q74 : NSA.Obj.El (Arr q73.obj q61.obj)) (q75 : NSA.Obj.El q73.obj → NSA.Obj.El I) (q76 : Plot q75) => have q79 := (fun (q77 : NSA.Obj.El q73.obj) => @ipair._proof_1 U (ProdObj I I) v (ipair i (q75 q77)) :);
        have q80 := (@legal_auto _ _ _ q24 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U q19 v) q73 :); have q82 := (fun (q81 : NSA.Obj.El q73.obj) => @ipair._proof_1 I I i (q75 q81) :);
        have q83 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q24 q26 q73) q76 :); have q84 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i_1 => ipair i (q75 i_1)) q80
        (@Transfer.Prog.plot_read _ _ _ _ _ _ q82 q83) :); (@Plot.app _ _ _ _ _ _ _ _ (l q73) (fun i_1 => point v i (q75 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q79 q84) :) :); have q87 := (@plot_fun q61 (fun i => NSA.Obj.El I)
        (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i_1 j => F (point v i j)) q86 :); have q102 := (fun (q88 : Probe) (q89 : NSA.Obj.El (Arr q88.obj q61.obj))
        (q90 : NSA.Obj.El q88.obj → NSA.Obj.El I) (q91 : Plot q90) => have q94 := (fun (q92 : NSA.Obj.El q88.obj) => @ipair._proof_1 U (ProdObj I I) (q62 (ieval q89 q92)) (ipair i (q90 q92)) :); have q95 := (Plot.app
        (@legal_ieval_const q88.obj q61.obj q89 q88) (plot_id q88) :); have q96 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q18 q19 q88) (Plot.app (Plot.asLegal q63 q88) q95) :); have q98 := (fun
        (q97 : NSA.Obj.El q88.obj) => @ipair._proof_1 I I i (q90 q97) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q24 q26 q88) q91 :); have q100 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _
        (fun i_1 => ipair i (q90 i_1)) q96 (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q99) :); (@Plot.app _ _ _ _ _ _ _ _ (l q88) (fun i_1 => point (q62 (ieval q89 i_1)) i (q90 i_1)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q94 q100) :) :);
        have q103 := (@plot_fun q61 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i_1 j => F (point (q62 i_1) i j)) q102 :);
        (Plot.app (Plot.app q72 q87) q103 :)
      have q105 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => gap (f v) (f i)) q104
      have q106 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q57) (fun i => gap (f v) (f i)) q105
      have q107 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
      have q108 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
      have q109 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q58) (4 * gap (f v) (g v)) rfl
      have q110 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q58 q59 _ (@instSupportSupp U q57)
      have q111 := @Scale.instIsStrictOrderedRingR G
      exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q60 (Sums.add _ (Sums.mul_left _ 6 q106) q109) True.intro q0)); intro u
  rw [gap_comm (f v)]
  exact gap_shift (p v) (f u) (f v) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ =>
    (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push
    ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) u) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) i) J) ‹Plot x›))))) (by exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) v) J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty I) I) i) J) ‹Plot x›)))))

set_option maxHeartbeats 4000000 in
/-- Decompose variance via cloud variance (using cloud expansion),
swap cost and variance on last-location slices. On the slices charge any
expansion defect too. -/
theorem bound {d : G.R} (ex : Expands d V c) (b : ∀ z, (F z).Within 0 1) :
    variance F ≤ₐ[d]
      12 * ravg (fun u => ravg fun i => price p (fun j => F (point u i j))) +
      4000000 * edge (move p c) F := by
  have a : air F ≤ₐ[d] 100 * sky F c := by
    unfold air sky
    (suffices q0 : ∀ (i : NSA.Obj.El I), AlmostLE d (ravg fun j => variance fun u => F (point u i j)) (100 * ravg fun j => edge c fun u => F (point u i j)) from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3 qi4 qi5 qi6
        let q4 : (Space.{1}) := internalSpace Dyn
        have q33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
        let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)
        let q39 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
        let q49 := Space.witness q4
        have q51 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app
          (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :); have q11 := (plot_proof (fun
          (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q48 := (fun (q13 : Probe) (q14 : NSA.Obj.El
          (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :); have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl
          (GermKit.U.standard Type)) U q13 :); have q19 := (Plot.app (Plot.app (@legal_variance G kx C q13) q17) q18 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q13.obj) => qi1) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun
          (q20 : NSA.Obj.El q13.obj) => qi1) q21 :); have q24 := (plot_proof (fun (q23 : NSA.Obj.El q13.obj) => qi2) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun (q23 : NSA.Obj.El q13.obj) => qi2) q24 :); have q46 := (fun
          (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q13.obj)) (q28 : NSA.Obj.El q26.obj → NSA.Obj.El U) (q29 : Plot q28) => have q32 := (fun (q30 : NSA.Obj.El q26.obj) => @ipair._proof_1 U (ProdObj I I) (q28 q30) (ipair (q2 (ieval q14
          (ieval q27 q30))) (q15 (ieval q27 q30))) :); have q35 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q34 q26) q29 :); have q38 := (fun (q36 : NSA.Obj.El q26.obj) => @ipair._proof_1 I I (q2 (ieval q14
          (ieval q27 q36))) (q15 (ieval q27 q36)) :); have q40 := (Plot.app (@legal_ieval_const q26.obj q13.obj q27 q26) (plot_id q26) :); have q41 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q26) q40 :);
          have q42 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q39 q26) (Plot.app (Plot.asLegal q3 q26) q41) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q42 (Plot.app (Plot.asLegal q16 q26) q40) :);
          have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q14 (ieval q27 i))) (q15 (ieval q27 i))) q35 (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q43) :); (@Plot.app _ _ _ _ _ _ _ _ (l q26) (fun i =>
          point (q28 i) (q2 (ieval q14 (ieval q27 i))) (q15 (ieval q27 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q44) :) :); have q47 := (@plot_fun q13 (fun i => NSA.Obj.El U) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i =>
          instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u => F (point u (q2 (ieval q14 i)) (q15 i))) q46 :); (Plot.app q25 q47 :) :); have q50 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49
          (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => variance fun u => F (point u (q2 i) j)) q48 :); (Plot.app q12 q50 :)
        have q52 := @instHFiniteOfTestable _ qi3
        have q53 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => variance fun u => F (point u i j)) q51
        let q54 := HDist.measure (HDist.unif I)
        have q55 := @HMeasure.slim_of_testable _ q54 qi3
        have q56 := @instModMassMeasure I G (HDist.unif I)
        have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => variance fun u => F (point u i j)) q53
        have q113 := fun (q58 : Probe) (q59 : NSA.Obj.El q58.obj → NSA.Obj.El I) (q60 : Plot q59) => have q61 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q58 :); have q63 := (plot_proof (fun
          (q62 : NSA.Obj.El q58.obj) => qi3) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q58) q61) (fun (q62 : NSA.Obj.El q58.obj) => qi3) q63 :); have q66 := (plot_proof (fun (q65 : NSA.Obj.El q58.obj) =>
          q52) :); have q67 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun (q65 : NSA.Obj.El q58.obj) => q52) q66 :); have q69 := (plot_proof (fun (q68 : NSA.Obj.El q58.obj) => qi4) :); have q70 := (@Plot.app _ _ _ _ _ _ _ _ q67 (fun
          (q68 : NSA.Obj.El q58.obj) => qi4) q69 :); have q111 := (fun (q71 : Probe) (q72 : NSA.Obj.El (Arr q71.obj q58.obj)) (q73 : NSA.Obj.El q71.obj → NSA.Obj.El I) (q74 : Plot q73) => have q75 := (@legal_auto _ _ _
          (@Obj.instAllLegal G kx C) V q71 :); have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q71 :); have q77 := (Plot.app (Plot.app (@legal_edge G kx C q71) q75) q76 :); have q78 := (@legal_auto _ _ _
          (NSA.instAllLegalEl (GermKit.U.standard Type)) J q71 :); have q80 := (plot_proof (fun (q79 : NSA.Obj.El q71.obj) => qi1) :); have q81 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q77 q78) (fun (q79 : NSA.Obj.El q71.obj) => qi1) q80 :);
          have q83 := (plot_proof (fun (q82 : NSA.Obj.El q71.obj) => qi5) :); have q84 := (@Plot.app _ _ _ _ _ _ _ _ q81 (fun (q82 : NSA.Obj.El q71.obj) => qi5) q83 :); have q86 := (plot_proof (fun (q85 : NSA.Obj.El q71.obj) => qi2) :);
          have q87 := (@Plot.app _ _ _ _ _ _ _ _ q84 (fun (q85 : NSA.Obj.El q71.obj) => qi2) q86 :); have q89 := (plot_proof (fun (q88 : NSA.Obj.El q71.obj) => qi6) :); have q90 := (@Plot.app _ _ _ _ _ _ _ _ q87 (fun
          (q88 : NSA.Obj.El q71.obj) => qi6) q89 :); have q91 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net U J)) c q71 :); have q109 := (fun (q92 : Probe) (q93 : NSA.Obj.El (Arr q92.obj q71.obj)) (q94 : NSA.Obj.El q92.obj → NSA.Obj.El U)
          (q95 : Plot q94) => have q98 := (fun (q96 : NSA.Obj.El q92.obj) => @ipair._proof_1 U (ProdObj I I) (q94 q96) (ipair (q59 (ieval q72 (ieval q93 q96))) (q73 (ieval q93 q96))) :); have q99 := (Transfer.Prog.plot_push _ (fun ρ =>
          ρ.1.2) (@legal_auto _ _ _ q33 q34 q92) q95 :); have q102 := (fun (q100 : NSA.Obj.El q92.obj) => @ipair._proof_1 I I (q59 (ieval q72 (ieval q93 q100))) (q73 (ieval q93 q100)) :); have q103 := (Plot.app
          (@legal_ieval_const q92.obj q71.obj q93 q92) (plot_id q92) :); have q104 := (Plot.app (@legal_ieval_const q71.obj q58.obj q72 q92) q103 :); have q105 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q39 q92)
          (Plot.app (Plot.asLegal q60 q92) q104) :); have q106 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q105 (Plot.app (Plot.asLegal q74 q92) q103) :); have q107 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair
          (q59 (ieval q72 (ieval q93 i))) (q73 (ieval q93 i))) q99 (@Transfer.Prog.plot_read _ _ _ _ _ _ q102 q106) :); (@Plot.app _ _ _ _ _ _ _ _ (l q92) (fun i => point (q94 i) (q59 (ieval q72 (ieval q93 i))) (q73 (ieval q93 i)))
          (@Transfer.Prog.plot_read _ _ _ _ _ _ q98 q107) :) :); have q110 := (@plot_fun q71 (fun i => NSA.Obj.El U) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u =>
          F (point u (q59 (ieval q72 i)) (q73 i))) q109 :); (Plot.app (Plot.app q90 q91) q110 :) :); have q112 := (@plot_fun q58 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q49 (fun i => instLawElInternalSpaceDyn I) (fun i x =>
          Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => edge c fun u => F (point u (q59 i) j)) q111 :); (Plot.app q70 q112 :)
        have q114 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => edge c fun u => F (point u i j)) q113
        have q115 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q54) (fun i => ravg fun j => edge c fun u => F (point u i j)) q114
        have q116 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
        have q117 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
        have q118 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q55 q56 _ (@instSupportSupp I q54)
        have q119 := @Scale.instIsStrictOrderedRingR G
        have q120 := @instDisplayRElRexpectOfNat _ G _ q55
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false d) _ _ _ _ q57 (Sums.mul_left _ 100 q115) q117 q0)); intro; 
                      (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7; exact (∀ (i : NSA.Obj.El I), AlmostLE d (variance fun u => F (point u qi7 i)) (100 * edge c fun u => F (point u qi7 i))) : Prop) from (by
                          rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7
                          set_option backward.isDefEq.respectTransparency false in
                          let q4 := internalSpace Dyn
                          have q20 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                          let q21 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)
                          have q25 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                          let q26 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ =>
                            Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) qi7
                          have q33 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) U q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun (q8 : NSA.Obj.El q1.obj) => qi1) (plot_proof (fun
                            (q8 : NSA.Obj.El q1.obj) => qi1)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi2) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi2) q11 :); have q31 := (fun
                            (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El U) (q16 : Plot q15) => have q19 := (fun (q17 : NSA.Obj.El q13.obj) => @ipair._proof_1 U (ProdObj I I) (q15 q17)
                            (ipair qi7 (q2 (ieval q14 q17))) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q13) q16 :); have q24 := (fun (q23 : NSA.Obj.El q13.obj) => @ipair._proof_1 I I qi7 (q2
                            (ieval q14 q23)) :); have q27 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :); have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q25 q26 q13) (Plot.app
                            (Plot.asLegal q3 q13) q27) :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair qi7 (q2 (ieval q14 i))) q22 (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q28) :);
                            (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => point (q15 i) qi7 (q2 (ieval q14 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q29) :) :); have q32 := (@plot_fun q1 (fun i => NSA.Obj.El U) (fun i x =>
                            Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u => F (point u qi7 (q2 i))) q31 :); (Plot.app q12 q32 :)
                          have q34 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun u => F (point u qi7 i)) q33
                          have q35 := @instHFiniteOfTestable _ qi3
                          let q36 := HDist.measure (HDist.unif I)
                          have q37 := @HMeasure.slim_of_testable _ q36 qi3
                          have q38 := @instModMassMeasure I G (HDist.unif I)
                          have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i => variance fun u => F (point u qi7 i)) q34
                          have q76 := fun (q40 : Probe) (q41 : NSA.Obj.El q40.obj → NSA.Obj.El I) (q42 : Plot q41) => have q43 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q40 :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                            (GermKit.U.standard Type)) U q40 :); have q45 := (Plot.app (Plot.app (@legal_edge G kx C q40) q43) q44 :); have q46 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q40 :);
                            have q48 := (plot_proof (fun (q47 : NSA.Obj.El q40.obj) => qi1) :); have q49 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q45 q46) (fun (q47 : NSA.Obj.El q40.obj) => qi1) q48 :); have q51 := (plot_proof (fun
                            (q50 : NSA.Obj.El q40.obj) => qi5) :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ q49 (fun (q50 : NSA.Obj.El q40.obj) => qi5) q51 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q40.obj) => qi2) :);
                            have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q40.obj) => qi2) q54 :); have q57 := (plot_proof (fun (q56 : NSA.Obj.El q40.obj) => qi6) :); have q58 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun
                            (q56 : NSA.Obj.El q40.obj) => qi6) q57 :); have q59 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net U J)) c q40 :); have q74 := (fun (q60 : Probe) (q61 : NSA.Obj.El (Arr q60.obj q40.obj))
                            (q62 : NSA.Obj.El q60.obj → NSA.Obj.El U) (q63 : Plot q62) => have q66 := (fun (q64 : NSA.Obj.El q60.obj) => @ipair._proof_1 U (ProdObj I I) (q62 q64) (ipair qi7 (q41 (ieval q61 q64))) :);
                            have q67 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q20 q21 q60) q63 :); have q69 := (fun (q68 : NSA.Obj.El q60.obj) => @ipair._proof_1 I I qi7 (q41 (ieval q61 q68)) :);
                            have q70 := (Plot.app (@legal_ieval_const q60.obj q40.obj q61 q60) (plot_id q60) :); have q71 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q25 q26 q60) (Plot.app
                            (Plot.asLegal q42 q60) q70) :); have q72 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair qi7 (q41 (ieval q61 i))) q67 (@Transfer.Prog.plot_read _ _ _ _ _ _ q69 q71) :);
                            (@Plot.app _ _ _ _ _ _ _ _ (l q60) (fun i => point (q62 i) qi7 (q41 (ieval q61 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q66 q72) :) :); have q75 := (@plot_fun q40 (fun i => NSA.Obj.El U) (fun i x =>
                            Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u => F (point u qi7 (q41 i))) q74 :); (Plot.app (Plot.app q58 q59) q75 :)
                          have q77 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 (Space.witness q4) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge c fun u => F (point u qi7 i)) q76
                          have q78 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q36) (fun i => edge c fun u => F (point u qi7 i)) q77
                          have q79 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                          have q80 := @Grow.refl (Scale.R G) Scale.instFieldR Scale.instLinearOrderR d 1
                          have q81 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q37 q38 _ (@instSupportSupp I q36)
                          have q82 := @Scale.instIsStrictOrderedRingR G
                          have q83 := @instDisplayRElRexpectOfNat _ G _ q37
                          exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendAlmostLEOfDisplay ravg false d) _ _ _ _ q39 (Sums.mul_left _ 100 q78) q80 q0)); intro
    exact ex _ (by (rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
      ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto
      (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J) ‹Plot x›) (legal_auto
      (ipair p4_7 p4_8) J))))) (fun _ => b _)
  have s : 0 ≤ swap F := by
    unfold swap; (suffices q0 : ∀ (i : NSA.Obj.El U), 0 ≤ ravg fun i_1 => gap (fun j => F (point i j i_1)) fun j => F (point i i_1 j) from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3 qi4 _ _
                     have q1 := @instHFiniteOfTestable _ qi1
                     have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif U)) qi1
                     have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                     let q7 : (Space.{1}) := internalSpace Dyn
                     have q37 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                     let q38 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)
                     let q45 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                     have q73 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El U) (q6 : Plot q5) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _
                       (Plot.app (@legal_ravg.{0} G q4) q8) (fun (q9 : NSA.Obj.El q4.obj) => qi3) (plot_proof (fun (q9 : NSA.Obj.El q4.obj) => qi3)) :); have q12 := (fun (q11 : NSA.Obj.El q4.obj) => @instHFiniteOfTestable _ qi3 :);
                       have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 q12 (plot_proof q12) :); have q15 := (plot_proof (fun (q14 : NSA.Obj.El q4.obj) => qi4) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q4.obj) =>
                       qi4) q15 :); have q71 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q4.obj)) (q19 : NSA.Obj.El q17.obj → NSA.Obj.El I) (q20 : Plot q19) => have q21 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q17 :);
                       have q22 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q17 :); have q23 := (Plot.app (Plot.app (@legal_gap G kx C q17) q21) q22 :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q17.obj) =>
                       qi3) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 (fun (q24 : NSA.Obj.El q17.obj) => qi3) q25 :); have q28 := (plot_proof (fun (q27 : NSA.Obj.El q17.obj) => qi4) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun
                       (q27 : NSA.Obj.El q17.obj) => qi4) q28 :); have q50 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q17.obj)) (q32 : NSA.Obj.El q30.obj → NSA.Obj.El I) (q33 : Plot q32) => have q36 := (fun
                       (q34 : NSA.Obj.El q30.obj) => @ipair._proof_1 U (ProdObj I I) (q5 (ieval q18 (ieval q31 q34))) (ipair (q32 q34) (q19 (ieval q31 q34))) :); have q39 := (Plot.app (@legal_ieval_const q30.obj q17.obj q31 q30)
                       (plot_id q30) :); have q40 := (Plot.app (@legal_ieval_const q17.obj q4.obj q18 q30) q39 :); have q41 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q37 q38 q30) (Plot.app
                       (Plot.asLegal q6 q30) q40) :); have q44 := (fun (q42 : NSA.Obj.El q30.obj) => @ipair._proof_1 I I (q32 q42) (q19 (ieval q31 q42)) :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
                       (@legal_auto _ _ _ q37 q45 q30) q33 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q46 (Plot.app (Plot.asLegal q20 q30) q39) :); have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
                       ipair (q32 i) (q19 (ieval q31 i))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q47) :); (@Plot.app _ _ _ _ _ _ _ _ (l q30) (fun i => point (q5 (ieval q18 (ieval q31 i))) (q32 i) (q19 (ieval q31 i)))
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q36 q48) :) :); have q51 := (@plot_fun q17 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace)
                       (fun i j => F (point (q5 (ieval q18 i)) j (q19 i))) q50 :); have q69 := (fun (q52 : Probe) (q53 : NSA.Obj.El (Arr q52.obj q17.obj)) (q54 : NSA.Obj.El q52.obj → NSA.Obj.El I) (q55 : Plot q54) => have q58 := (fun
                       (q56 : NSA.Obj.El q52.obj) => @ipair._proof_1 U (ProdObj I I) (q5 (ieval q18 (ieval q53 q56))) (ipair (q19 (ieval q53 q56)) (q54 q56)) :); have q59 := (Plot.app (@legal_ieval_const q52.obj q17.obj q53 q52)
                       (plot_id q52) :); have q60 := (Plot.app (@legal_ieval_const q17.obj q4.obj q18 q52) q59 :); have q61 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q37 q38 q52) (Plot.app
                       (Plot.asLegal q6 q52) q60) :); have q64 := (fun (q62 : NSA.Obj.El q52.obj) => @ipair._proof_1 I I (q19 (ieval q53 q62)) (q54 q62) :); have q65 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
                       (@legal_auto _ _ _ q37 q45 q52) (Plot.app (Plot.asLegal q20 q52) q59) :); have q66 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q65 q55 :); have q67 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
                       ipair (q19 (ieval q53 i)) (q54 i)) q61 (@Transfer.Prog.plot_read _ _ _ _ _ _ q64 q66) :); (@Plot.app _ _ _ _ _ _ _ _ (l q52) (fun i => point (q5 (ieval q18 (ieval q53 i))) (q19 (ieval q53 i)) (q54 i))
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q58 q67) :) :); have q70 := (@plot_fun q17 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q7 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace)
                       (fun i j => F (point (q5 (ieval q18 i)) (q19 i) j)) q69 :); (Plot.app (Plot.app q29 q51) q70 :) :); have q72 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q7 (Space.witness q7) (fun i =>
                       instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => gap (fun j => F (point (q5 i) j i_1)) fun j => F (point (q5 i) i_1 j)) q71 :); (Plot.app q16 q72 :)
                     have q74 := @instHFiniteOfTestable _ qi3
                     have q75 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q7 (Space.witness q7) (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => gap (fun j => F
                       (point i j i_1)) fun j => F (point i i_1 j)) q73
                     have q76 := @instModMassMeasure U G (HDist.unif U)
                     have q77 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval (HDist.measure (HDist.unif U))) (fun i => ravg fun i_1 => gap (fun j => F (point i j i_1)) fun j => F (point i i_1 j)) q75
                     have q78 := @instSupportSupp U (HDist.measure (HDist.unif U))
                     have q79 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q76 _ q78
                     have q80 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q77 True.intro q0)); intro; 
                                   (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ gap (fun j => F (point qi3 j i)) fun j => F (point qi3 i j)) : Prop) from (by
                                       rename_i qi1 qi2 _ _ qi3
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @instHFiniteOfTestable _ qi1
                                       have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                       have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                       have q21 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                       let q22 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                         (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) qi3
                                       have q26 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                       let q27 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                                       have q52 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _
                                         (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.app (@legal_gap G kx C q4) q7) q8) (fun (q9 : NSA.Obj.El q4.obj) => qi1) (plot_proof
                                         (fun (q9 : NSA.Obj.El q4.obj) => qi1)) :); have q12 := (plot_proof (fun (q11 : NSA.Obj.El q4.obj) => qi2) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q4.obj) => qi2) q12 :);
                                         have q33 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q4.obj)) (q16 : NSA.Obj.El q14.obj → NSA.Obj.El I) (q17 : Plot q16) => have q20 := (fun (q18 : NSA.Obj.El q14.obj) => @ipair._proof_1 U
                                         (ProdObj I I) qi3 (ipair (q16 q18) (q5 (ieval q15 q18))) :); have q25 := (fun (q23 : NSA.Obj.El q14.obj) => @ipair._proof_1 I I (q16 q23) (q5 (ieval q15 q23)) :);
                                         have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q26 q27 q14) q17 :); have q29 := (Plot.app (@legal_ieval_const q14.obj q4.obj q15 q14) (plot_id q14) :);
                                         have q30 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q28 (Plot.app (Plot.asLegal q6 q14) q29) :); have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q16 i) (q5
                                         (ieval q15 i))) (@legal_auto _ _ _ q21 q22 q14) (@Transfer.Prog.plot_read _ _ _ _ _ _ q25 q30) :); (@Plot.app _ _ _ _ _ _ _ _ (l q14) (fun i => point qi3 (q16 i) (q5 (ieval q15 i)))
                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q31) :) :); have q34 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i =>
                                         instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point qi3 j (q5 i))) q33 :); have q50 := (fun (q35 : Probe) (q36 : NSA.Obj.El (Arr q35.obj q4.obj))
                                         (q37 : NSA.Obj.El q35.obj → NSA.Obj.El I) (q38 : Plot q37) => have q41 := (fun (q39 : NSA.Obj.El q35.obj) => @ipair._proof_1 U (ProdObj I I) qi3 (ipair (q5 (ieval q36 q39)) (q37 q39)) :);
                                         have q44 := (fun (q42 : NSA.Obj.El q35.obj) => @ipair._proof_1 I I (q5 (ieval q36 q42)) (q37 q42) :); have q45 := (Plot.app (@legal_ieval_const q35.obj q4.obj q36 q35) (plot_id q35) :);
                                         have q46 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q26 q27 q35) (Plot.app (Plot.asLegal q6 q35) q45) :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q46 q38 :);
                                         have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q5 (ieval q36 i)) (q37 i)) (@legal_auto _ _ _ q21 q22 q35) (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q47) :);
                                         (@Plot.app _ _ _ _ _ _ _ _ (l q35) (fun i => point qi3 (q5 (ieval q36 i)) (q37 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q48) :) :); have q51 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x =>
                                         Obj.Flag V) (internalSpace Dyn) (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point qi3 (q5 i) j)) q50 :); (Plot.app (Plot.app q13 q34) q51 :)
                                       have q53 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => gap (fun j => F (point qi3 j i)) fun j => F (point qi3 i j)) q52
                                       have q54 := @instModMassMeasure I G (HDist.unif I)
                                       have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => gap (fun j => F (point qi3 j i)) fun j => F (point qi3 i j)) q53
                                       have q56 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                       have q57 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q54 _ q56
                                       have q58 := @Scale.instIsStrictOrderedRingR G
                                       exact @Sums.pointwise _ _ _ _ _ _ false
                                         (Attains.instAscendLe ravg false) _ _ _ _ q3 q55 True.intro q0)); intro; exact gap_nonneg (lF := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) p4_7) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) J) ‹Plot x›) (legal_auto p4_8 J)))))) (lH := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) p4_7) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) p4_8) J) ‹Plot x›))))) _ _
  have t : 0 ≤ turn F p := by
    unfold turn; (suffices q0 : ∀ (i : NSA.Obj.El U), 0 ≤ ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2 from (by
                     set_option backward.isDefEq.respectTransparency false in
                     rename_i qi1 qi2 qi3 qi4 _ _
                     have q1 := @instHFiniteOfTestable _ qi1
                     have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif U)) qi1
                     have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                     have q38 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                     let q69 : (Space.{1}) := Space.witness (internalSpace Dyn)
                     have q72 := @instHFiniteOfTestable _ qi3
                     have q74 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El U) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _
                       (Plot.app (@legal_ravg.{0} G q4) q7) (fun (q8 : NSA.Obj.El q4.obj) => qi3) (plot_proof (fun (q8 : NSA.Obj.El q4.obj) => qi3)) :); have q11 := (fun (q10 : NSA.Obj.El q4.obj) => @instHFiniteOfTestable _ qi3 :);
                       have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 q11 (plot_proof q11) :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q4.obj) => qi4) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q4.obj) =>
                       qi4) q14 :); have q71 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q4.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                       (GermKit.U.standard Type)) I q16 :); have q22 := (plot_proof (fun (q21 : NSA.Obj.El q16.obj) => qi3) :); have q23 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q16) q20) (fun (q21 : NSA.Obj.El q16.obj) =>
                       qi3) q22 :); have q25 := (fun (q24 : NSA.Obj.El q16.obj) => @instHFiniteOfTestable _ qi3 :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ q23 q25 (plot_proof q25) :); have q28 := (plot_proof (fun
                       (q27 : NSA.Obj.El q16.obj) => qi4) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun (q27 : NSA.Obj.El q16.obj) => qi4) q28 :); have q68 := (fun (q30 : Probe) (q31 : NSA.Obj.El (Arr q30.obj q16.obj))
                       (q32 : NSA.Obj.El q30.obj → NSA.Obj.El I) (q33 : Plot q32) => have q34 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q30 :); have q37 := (fun (q35 : NSA.Obj.El q30.obj) => @ipair._proof_1 U (ProdObj I I) (q5
                       (ieval q17 (ieval q31 q35))) (ipair (q18 (ieval q31 q35)) (q32 q35)) :); have q39 := (@legal_auto _ _ _ q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) q30 :); have q40 := (Plot.app (@legal_ieval_const q30.obj q16.obj q31 q30) (plot_id q30) :);
                       have q41 := (Plot.app (@legal_ieval_const q16.obj q4.obj q17 q30) q40 :); have q42 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q39 (Plot.app (Plot.asLegal q6 q30) q41) :); have q45 := (fun
                       (q43 : NSA.Obj.El q30.obj) => @ipair._proof_1 I I (q18 (ieval q31 q43)) (q32 q43) :); have q46 := (@legal_auto _ _ _ q38 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                       (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) q30 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q46 (Plot.app (Plot.asLegal q19 q30) q40) :);
                       have q48 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q47 q33 :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q18 (ieval q31 i)) (q32 i)) q42
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q45 q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (l q30) (fun i => point (q5 (ieval q17 (ieval q31 i))) (q18 (ieval q31 i)) (q32 i))
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q37 q49) :); have q51 := (Plot.app (Plot.app (@Flag.legal_d G kx C q30) q34) q50 :); have q54 := (fun (q52 : NSA.Obj.El q30.obj) => @ipair._proof_1 U (ProdObj I I) (q5 (ieval q17
                       (ieval q31 q52))) (ipair (q18 (ieval q31 q52)) (HEquiv.eval (ieval p (q5 (ieval q17 (ieval q31 q52)))) (q32 q52))) :); have q57 := (fun (q55 : NSA.Obj.El q30.obj) => @ipair._proof_1 I I (q18 (ieval q31 q55))
                       (HEquiv.eval (ieval p (q5 (ieval q17 (ieval q31 q55)))) (q32 q55)) :); have q60 := (fun (q58 : NSA.Obj.El q30.obj) => @HEquiv.eval._proof_1 I I (ieval p (q5 (ieval q17 (ieval q31 q58)))) (q32 q58) :);
                       have q61 := (Plot.app (@legal_ieval_const U (HPerm I) p q30) (Plot.app (Plot.asLegal q6 q30) q41) :); have q62 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 ≃ ρ.2) q46 q61 :); have q63 := (Transfer.Prog.plot_push _
                       (fun ρ => ρ.1.1.2) q62 q33 :); have q64 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p (q5 (ieval q17 (ieval q31 i)))) (q32 i)) q47
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q60 q63) :); have q65 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q18 (ieval q31 i)) (HEquiv.eval (ieval p (q5 (ieval q17 (ieval q31 i)))) (q32 i))) q42
                       (@Transfer.Prog.plot_read _ _ _ _ _ _ q57 q64) :); have q66 := (@Plot.app _ _ _ _ _ _ _ _ (l q30) (fun i => point (q5 (ieval q17 (ieval q31 i))) (q18 (ieval q31 i)) (HEquiv.eval (ieval p (q5 (ieval q17
                       (ieval q31 i)))) (q32 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q54 q65) :); (Plot.app (@Scale.legal_pow G 2 q30) (Plot.app q51 q66) :) :); have q70 := (@plot_fun q16 (fun i => NSA.Obj.El I) (fun i x => Scale.R G)
                       (internalSpace Dyn) q69 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point (q5 (ieval q17 i)) (q18 i) j)) (F (point (q5 (ieval q17 i)) (q18 i)
                       (HEquiv.eval (ieval p (q5 (ieval q17 i))) j))) ^ 2) q68 :); (Plot.app q29 q70 :) :); have q73 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) (internalSpace Dyn) q69 (fun i =>
                       instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => ravg fun j => Flag.d (F (point (q5 i) i_1 j)) (F (point (q5 i) i_1 (HEquiv.eval (ieval p (q5 i)) j))) ^ 2) q71 :);
                       (Plot.app q15 q73 :)
                     have q75 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) (internalSpace Dyn) q69 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F
                       (point i i_1 j)) (F (point i i_1 (HEquiv.eval (ieval p i) j))) ^ 2) q74
                     have q76 := @instModMassMeasure U G (HDist.unif U)
                     have q77 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval (HDist.measure (HDist.unif U))) (fun i => ravg fun i_1 => ravg fun j => Flag.d (F (point i i_1 j)) (F (point i i_1
                       (HEquiv.eval (ieval p i) j))) ^ 2) q75
                     have q78 := @instSupportSupp U (HDist.measure (HDist.unif U))
                     have q79 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q76 _ q78
                     have q80 := @Scale.instIsStrictOrderedRingR G
                     exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q77 True.intro q0)); intro; 
                                   (suffices q0 : (by rename_i qi1 qi2 _ _ qi3; exact (∀ (i : NSA.Obj.El I), 0 ≤ ravg fun j => Flag.d (F (point qi3 i j)) (F (point qi3 i (HEquiv.eval (ieval p qi3) j))) ^ 2) : Prop) from (by
                                       rename_i qi1 qi2 _ _ qi3
                                       set_option backward.isDefEq.respectTransparency false in
                                       have q1 := @instHFiniteOfTestable _ qi1
                                       have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                       have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                       have q23 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                       have q28 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                       let q29 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                                       have q45 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                       have q54 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :);
                                         have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg G q4) q7) (fun (q8 : NSA.Obj.El q4.obj) => qi1) (plot_proof (fun (q8 : NSA.Obj.El q4.obj) => qi1)) :);
                                         have q11 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q4.obj) => q1) (plot_proof (fun (q10 : NSA.Obj.El q4.obj) => q1)) :); have q13 := (plot_proof (fun (q12 : NSA.Obj.El q4.obj) =>
                                         qi2) :); have q14 := (@Plot.app _ _ _ _ _ _ _ _ q11 (fun (q12 : NSA.Obj.El q4.obj) => qi2) q13 :); have q52 := (fun (q15 : Probe) (q16 : NSA.Obj.El (Arr q15.obj q4.obj))
                                         (q17 : NSA.Obj.El q15.obj → NSA.Obj.El I) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q15 :); have q22 := (fun (q20 : NSA.Obj.El q15.obj) => @ipair._proof_1 U
                                         (ProdObj I I) qi3 (ipair (q5 (ieval q16 q20)) (q17 q20)) :); have q24 := (@legal_auto _ _ _ q23 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push
                                         ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) qi3) q15 :);
                                         have q27 := (fun (q25 : NSA.Obj.El q15.obj) => @ipair._proof_1 I I (q5 (ieval q16 q25)) (q17 q25) :); have q30 := (Plot.app (@legal_ieval_const q15.obj q4.obj q16 q15) (plot_id q15) :);
                                         have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q28 q29 q15) (Plot.app (Plot.asLegal q6 q15) q30) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q31 q18 :);
                                         have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q5 (ieval q16 i)) (q17 i)) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q32) :);
                                         have q34 := (@Plot.app _ _ _ _ _ _ _ _ (l q15) (fun i => point qi3 (q5 (ieval q16 i)) (q17 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q22 q33) :); have q35 := (Plot.app (Plot.app
                                         (@Flag.legal_d G kx C q15) q19) q34 :); have q38 := (fun (q36 : NSA.Obj.El q15.obj) => @ipair._proof_1 U (ProdObj I I) qi3 (ipair (q5 (ieval q16 q36)) (HEquiv.eval (ieval p qi3) (q17 q36))) :);
                                         have q41 := (fun (q39 : NSA.Obj.El q15.obj) => @ipair._proof_1 I I (q5 (ieval q16 q39)) (HEquiv.eval (ieval p qi3) (q17 q39)) :); have q44 := (fun (q42 : NSA.Obj.El q15.obj) =>
                                         @HEquiv.eval._proof_1 I I (ieval p qi3) (q17 q42) :); have q46 := (@legal_auto _ _ _ q45 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2) (HEquiv I I) q29
                                         (ieval p qi3)) q15 :); have q47 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q46 q18 :); have q48 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => HEquiv.eval (ieval p qi3)
                                         (q17 i)) q31 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q47) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q5 (ieval q16 i)) (HEquiv.eval (ieval p qi3)
                                         (q17 i))) q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q41 q48) :); have q50 := (@Plot.app _ _ _ _ _ _ _ _ (l q15) (fun i => point qi3 (q5 (ieval q16 i)) (HEquiv.eval (ieval p qi3) (q17 i)))
                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q38 q49) :); (Plot.app (@Scale.legal_pow G 2 q15) (Plot.app q35 q50) :) :); have q53 := (@plot_fun q4 (fun i => NSA.Obj.El I) (fun i x => Scale.R G)
                                         (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Flag.d (F (point qi3 (q5 i) j)) (F
                                         (point qi3 (q5 i) (HEquiv.eval (ieval p qi3) j))) ^ 2 :) q52 :); (Plot.app q14 q53 :)
                                       have q55 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                         (fun i => ravg fun j => Flag.d (F (point qi3 i j)) (F (point qi3 i (HEquiv.eval (ieval p qi3) j))) ^ 2 :) q54
                                       have q56 := @instModMassMeasure I G (HDist.unif I)
                                       have q57 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => ravg fun j => Flag.d (F (point qi3 i j)) (F (point qi3 i
                                         (HEquiv.eval (ieval p qi3) j))) ^ 2 :) q55
                                       have q58 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                       have q59 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q56 _ q58
                                       have q60 := @Scale.instIsStrictOrderedRingR G
                                       exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q57 True.intro q0)); intro; 
                                                     (suffices q0 : (by rename_i qi1 qi2 _ _ qi3 qi4; exact (∀ (i : NSA.Obj.El I), 0 ≤ Flag.d (F (point qi3 qi4 i)) (F (point qi3 qi4 (HEquiv.eval (ieval p qi3) i))) ^ 2) : Prop) from (by
                                                         rename_i qi1 qi2 _ _ qi3 qi4
                                                         set_option backward.isDefEq.respectTransparency false in
                                                         have q1 := @instHFiniteOfTestable _ qi1
                                                         have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi1
                                                         have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                                         have q11 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                                         let q15 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                           (GermKit.U.standard Type) Transfer.Prog.empty I) I
                                                         have q29 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × (ρ.1.2 ≃ ρ.2))))
                                                         have q36 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q10 := (fun
                                                           (q8 : NSA.Obj.El q4.obj) => @ipair._proof_1 U (ProdObj I I) qi3 (ipair qi4 (q5 q8)) :); have q12 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type)
                                                           (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                           (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) qi3) q4 :); have q14 := (fun (q13 : NSA.Obj.El q4.obj) => @ipair._proof_1 I I qi4 (q5 q13) :);
                                                           have q16 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I q15 qi4) q4 :); have q17 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                           ρ.1.2) q16 q6 :); have q18 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair qi4 (q5 i)) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q17) :);
                                                           have q19 := (@Plot.app _ _ _ _ _ _ _ _ (l q4) (fun i => point qi3 qi4 (q5 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q18) :); have q20 := (Plot.app (Plot.app
                                                           (@Flag.legal_d G kx C q4) q7) q19 :); have q23 := (fun (q21 : NSA.Obj.El q4.obj) => @ipair._proof_1 U (ProdObj I I) qi3 (ipair qi4 (HEquiv.eval (ieval p qi3) (q5 q21))) :);
                                                           have q26 := (fun (q24 : NSA.Obj.El q4.obj) => @ipair._proof_1 I I qi4 (HEquiv.eval (ieval p qi3) (q5 q24)) :); have q28 := (fun (q27 : NSA.Obj.El q4.obj) =>
                                                           @HEquiv.eval._proof_1 I I (ieval p qi3) (q5 q27) :); have q30 := (@legal_auto _ _ _ q29 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 ≃ ρ.2)
                                                           (HEquiv I I) q15 (ieval p qi3)) q4 :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.1.2) q30 q6 :); have q32 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i =>
                                                           HEquiv.eval (ieval p qi3) (q5 i)) q16 (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q31) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair qi4
                                                           (HEquiv.eval (ieval p qi3) (q5 i))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q26 q32) :); have q34 := (@Plot.app _ _ _ _ _ _ _ _ (l q4) (fun i => point qi3 qi4 (HEquiv.eval
                                                           (ieval p qi3) (q5 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q33) :); (Plot.app (@Scale.legal_pow G 2 q4) (Plot.app q20 q34) :)
                                                         have q37 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x =>
                                                           Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Flag.d (F (point qi3 qi4 i)) (F (point qi3 qi4 (HEquiv.eval (ieval p qi3) i))) ^ 2 :) q36
                                                         have q38 := @instModMassMeasure I G (HDist.unif I)
                                                         have q39 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => Flag.d (F (point qi3 qi4 i)) (F (point qi3 qi4
                                                           (HEquiv.eval (ieval p qi3) i))) ^ 2 :) q37
                                                         have q40 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                                         have q41 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q38 _ q40
                                                         have q42 := @Scale.instIsStrictOrderedRingR G
                                                         exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q39 True.intro q0)); intro; exact sq_nonneg _
  have u : 0 ≤ sky F c := by
    unfold sky; (suffices q0 : ∀ (i : NSA.Obj.El I), 0 ≤ ravg fun j => edge c fun u => F (point u i j) from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3 qi4 qi5 qi6
                    have q1 := @instHFiniteOfTestable _ qi3
                    have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi3
                    have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                    let q7 : (Space.{1}) := internalSpace Dyn
                    have q44 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                    have q61 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q4 :); have q10 := (@Plot.app _ _ _ _ _ _ _ _
                      (Plot.app (@legal_ravg.{0} G q4) q8) (fun (q9 : NSA.Obj.El q4.obj) => qi3) (plot_proof (fun (q9 : NSA.Obj.El q4.obj) => qi3)) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ q10 (fun (q11 : NSA.Obj.El q4.obj) => q1)
                      (plot_proof (fun (q11 : NSA.Obj.El q4.obj) => q1)) :); have q14 := (plot_proof (fun (q13 : NSA.Obj.El q4.obj) => qi4) :); have q15 := (@Plot.app _ _ _ _ _ _ _ _ q12 (fun (q13 : NSA.Obj.El q4.obj) => qi4) q14 :);
                      have q59 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q4.obj)) (q18 : NSA.Obj.El q16.obj → NSA.Obj.El I) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q16 :);
                      have q21 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q16 :); have q22 := (Plot.app (Plot.app (@legal_edge G kx C q16) q20) q21 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                      (GermKit.U.standard Type)) J q16 :); have q25 := (plot_proof (fun (q24 : NSA.Obj.El q16.obj) => qi1) :); have q26 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q22 q23) (fun (q24 : NSA.Obj.El q16.obj) => qi1) q25 :);
                      have q28 := (plot_proof (fun (q27 : NSA.Obj.El q16.obj) => qi5) :); have q29 := (@Plot.app _ _ _ _ _ _ _ _ q26 (fun (q27 : NSA.Obj.El q16.obj) => qi5) q28 :); have q31 := (plot_proof (fun (q30 : NSA.Obj.El q16.obj) =>
                      qi2) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q16.obj) => qi2) q31 :); have q34 := (plot_proof (fun (q33 : NSA.Obj.El q16.obj) => qi6) :); have q35 := (@Plot.app _ _ _ _ _ _ _ _ q32 (fun
                      (q33 : NSA.Obj.El q16.obj) => qi6) q34 :); have q36 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net U J)) c q16 :); have q57 := (fun (q37 : Probe) (q38 : NSA.Obj.El (Arr q37.obj q16.obj))
                      (q39 : NSA.Obj.El q37.obj → NSA.Obj.El U) (q40 : Plot q39) => have q43 := (fun (q41 : NSA.Obj.El q37.obj) => @ipair._proof_1 U (ProdObj I I) (q39 q41) (ipair (q5 (ieval q17 (ieval q38 q41))) (q18 (ieval q38 q41))) :);
                      have q45 := (@legal_auto _ _ _ q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U)
                      (ProdObj I I)) q37 :); have q46 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q45 q40 :); have q49 := (fun (q47 : NSA.Obj.El q37.obj) => @ipair._proof_1 I I (q5 (ieval q17 (ieval q38 q47))) (q18 (ieval q38 q47)) :);
                      have q50 := (@legal_auto _ _ _ q44 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                      (GermKit.U.standard Type) Transfer.Prog.empty I) I) q37 :); have q51 := (Plot.app (@legal_ieval_const q37.obj q16.obj q38 q37) (plot_id q37) :); have q52 := (Plot.app (@legal_ieval_const q16.obj q4.obj q17 q37) q51 :);
                      have q53 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q50 (Plot.app (Plot.asLegal q6 q37) q52) :); have q54 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q53 (Plot.app (Plot.asLegal q19 q37) q51) :);
                      have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q5 (ieval q17 (ieval q38 i))) (q18 (ieval q38 i))) q46 (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q54) :); (@Plot.app _ _ _ _ _ _ _ _
                      (l q37) (fun i => point (q39 i) (q5 (ieval q17 (ieval q38 i))) (q18 (ieval q38 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q55) :) :); have q58 := (@plot_fun q16 (fun i => NSA.Obj.El U) (fun i x => Obj.Flag V) q7
                      (Flag.space C) (fun i => instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u => F (point u (q5 (ieval q17 i)) (q18 i))) q57 :); (Plot.app (Plot.app q35 q36) q58 :) :); have q60 := (@plot_fun q4
                      (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q7 (Space.witness q7) (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => edge c fun u => F (point u (q5 i) j)) q59 :);
                      (Plot.app q15 q60 :)
                    have q62 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q7 (Space.witness q7) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun j => edge c fun u => F
                      (point u i j)) q61
                    have q63 := @instModMassMeasure I G (HDist.unif I)
                    have q64 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => ravg fun j => edge c fun u => F (point u i j)) q62
                    have q65 := @instSupportSupp I (HDist.measure (HDist.unif I))
                    have q66 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q63 _ q65
                    have q67 := @Scale.instIsStrictOrderedRingR G
                    exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendLe ravg false) _ _ _ _ q3 q64 True.intro q0)); intro; 
                                  (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7; exact (∀ (i : NSA.Obj.El I), 0 ≤ edge c fun u => F (point u qi7 i)) : Prop) from (by
                                      rename_i qi1 qi2 qi3 qi4 qi5 qi6 qi7
                                      set_option backward.isDefEq.respectTransparency false in
                                      have q1 := @instHFiniteOfTestable _ qi3
                                      have q2 := @HMeasure.slim_of_testable _ (HDist.measure (HDist.unif I)) qi3
                                      have q3 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q2) 0 rfl
                                      have q31 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                      have q36 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                      have q44 := fun (q4 : Probe) (q5 : NSA.Obj.El q4.obj → NSA.Obj.El I) (q6 : Plot q5) => have q7 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q4 :); have q8 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                        (GermKit.U.standard Type)) U q4 :); have q9 := (Plot.app (Plot.app (@legal_edge G kx C q4) q7) q8 :); have q10 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) J q4 :);
                                        have q12 := (plot_proof (fun (q11 : NSA.Obj.El q4.obj) => qi1) :); have q13 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q9 q10) (fun (q11 : NSA.Obj.El q4.obj) => qi1) q12 :); have q15 := (plot_proof (fun
                                        (q14 : NSA.Obj.El q4.obj) => qi5) :); have q16 := (@Plot.app _ _ _ _ _ _ _ _ q13 (fun (q14 : NSA.Obj.El q4.obj) => qi5) q15 :); have q18 := (plot_proof (fun (q17 : NSA.Obj.El q4.obj) => qi2) :);
                                        have q19 := (@Plot.app _ _ _ _ _ _ _ _ q16 (fun (q17 : NSA.Obj.El q4.obj) => qi2) q18 :); have q21 := (plot_proof (fun (q20 : NSA.Obj.El q4.obj) => qi6) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19
                                        (fun (q20 : NSA.Obj.El q4.obj) => qi6) q21 :); have q23 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net U J)) c q4 :); have q42 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q4.obj))
                                        (q26 : NSA.Obj.El q24.obj → NSA.Obj.El U) (q27 : Plot q26) => have q30 := (fun (q28 : NSA.Obj.El q24.obj) => @ipair._proof_1 U (ProdObj I I) (q26 q28) (ipair qi7 (q5 (ieval q25 q28))) :);
                                        have q32 := (@legal_auto _ _ _ q31 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                        (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) q24 :); have q33 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q32 q27 :); have q35 := (fun (q34 : NSA.Obj.El q24.obj) =>
                                        @ipair._proof_1 I I qi7 (q5 (ieval q25 q34)) :); have q37 := (@legal_auto _ _ _ q36 (Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) I (Transfer.Prog.push
                                        ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I) qi7) q24 :); have q38 := (Plot.app
                                        (@legal_ieval_const q24.obj q4.obj q25 q24) (plot_id q24) :); have q39 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q37 (Plot.app (Plot.asLegal q6 q24) q38) :);
                                        have q40 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair qi7 (q5 (ieval q25 i))) q33 (@Transfer.Prog.plot_read _ _ _ _ _ _ q35 q39) :); (@Plot.app _ _ _ _ _ _ _ _ (l q24)
                                        (fun i => point (q26 i) qi7 (q5 (ieval q25 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q40) :) :); have q43 := (@plot_fun q4 (fun i => NSA.Obj.El U) (fun i x => Obj.Flag V) (internalSpace Dyn)
                                        (Flag.space C) (fun i => instLawElInternalSpaceDyn U) (fun i x => Flag.instLawSpace) (fun i u => F (point u qi7 (q5 i))) q42 :); (Plot.app (Plot.app q22 q23) q43 :)
                                      have q45 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G)
                                        (fun i => edge c fun u => F (point u qi7 i)) q44
                                      have q46 := @instModMassMeasure I G (HDist.unif I)
                                      have q47 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval (HDist.measure (HDist.unif I))) (fun i => edge c fun u => F (point u qi7 i)) q45
                                      have q48 := @instSupportSupp I (HDist.measure (HDist.unif I))
                                      have q49 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q2 q46 _ q48
                                      have q50 := @Scale.instIsStrictOrderedRingR G
                                      exact @Sums.pointwise _ _ _ _ _ _ false
                                        (Attains.instAscendLe ravg false) _ _ _ _ q3 q47 True.intro q0)); intro; exact edge_nonneg (l := by rename_i p4_1 p4_2 p4_3 p4_4 p4_5 p4_6 p4_7 p4_8; exact fun I_1 => plot_fun fun J r x a => Plot.app (l J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (I ×ᵢ I)) J) ‹Plot x›) (legal_auto (ipair p4_7 p4_8) J)))) _ _
  have eq :
      ravg (fun u => ravg fun i => price p (fun j => F (point u i j))) =
        land F - 100 * ravg (fun u => ravg fun i => edge p (fun j => F (point u i j))) := by
    unfold price land; (suffices q0 : ∀ (i : NSA.Obj.El U), (ravg fun i_1 => (variance fun j => F (point i i_1 j)) - 100 * edge p fun j => F (point i i_1 j)) = (ravg fun i_1 => variance fun j => F (point i i_1 j)) - 100 * ravg fun i_1 =>
                          edge p fun j => F (point i i_1 j) from (by
                           set_option backward.isDefEq.respectTransparency false in
                           rename_i qi1 qi2 qi3 qi4 _ _
                           let q4 : (Space.{1}) := internalSpace Dyn
                           have q33 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                           let q34 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)
                           let q41 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                           let q63 := Space.witness q4
                           have q65 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El U) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (@Plot.app _ _ _ _ _ _ _ _
                             (Plot.app (@legal_ravg.{0} G q1) q5) (fun (q6 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q6 : NSA.Obj.El q1.obj) => qi3)) :); have q9 := (fun (q8 : NSA.Obj.El q1.obj) => @instHFiniteOfTestable _ qi3 :);
                             have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi4) :); have q12 := (@Plot.app _ _ _ _ _ _ _ _ (@Plot.app _ _ _ _ _ _ _ _ q7 q9 (plot_proof q9)) (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :);
                             have q62 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj)) (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q17 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q13 :);
                             have q18 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q13 :); have q19 := (Plot.app (Plot.app (@legal_variance G kx C q13) q17) q18 :); have q21 := (plot_proof (fun
                             (q20 : NSA.Obj.El q13.obj) => qi3) :); have q22 := (@Plot.app _ _ _ _ _ _ _ _ q19 (fun (q20 : NSA.Obj.El q13.obj) => qi3) q21 :); have q24 := (plot_proof (fun (q23 : NSA.Obj.El q13.obj) => qi4) :);
                             have q25 := (@Plot.app _ _ _ _ _ _ _ _ q22 (fun (q23 : NSA.Obj.El q13.obj) => qi4) q24 :); have q46 := (fun (q26 : Probe) (q27 : NSA.Obj.El (Arr q26.obj q13.obj)) (q28 : NSA.Obj.El q26.obj → NSA.Obj.El I)
                             (q29 : Plot q28) => have q32 := (fun (q30 : NSA.Obj.El q26.obj) => @ipair._proof_1 U (ProdObj I I) (q2 (ieval q14 (ieval q27 q30))) (ipair (q15 (ieval q27 q30)) (q28 q30)) :); have q35 := (Plot.app
                             (@legal_ieval_const q26.obj q13.obj q27 q26) (plot_id q26) :); have q36 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q26) q35 :); have q37 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2)
                             (@legal_auto _ _ _ q33 q34 q26) (Plot.app (Plot.asLegal q3 q26) q36) :); have q40 := (fun (q38 : NSA.Obj.El q26.obj) => @ipair._proof_1 I I (q15 (ieval q27 q38)) (q28 q38) :);
                             have q42 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q41 q26) (Plot.app (Plot.asLegal q16 q26) q35) :); have q43 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q42 q29 :);
                             have q44 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q15 (ieval q27 i)) (q28 i)) q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q43) :); (@Plot.app _ _ _ _ _ _ _ _ (l q26) (fun i =>
                             point (q2 (ieval q14 (ieval q27 i))) (q15 (ieval q27 i)) (q28 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q44) :) :); have q47 := (@plot_fun q13 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4
                             (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point (q2 (ieval q14 i)) (q15 i) j)) q46 :); have q48 := (Plot.app (@Scale.legal_sub G q13)
                             (Plot.app q25 q47) :); have q49 := (@legal_auto _ _ _ (Scale.instAllLegalR G) 100 q13 :); have q50 := (Plot.app (Plot.app (@legal_edge G kx C q13) q17) q18 :); have q51 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (GermKit.U.standard Type)) U q13 :); have q52 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q50 q51) (fun (q20 : NSA.Obj.El q13.obj) => qi3) q21 :); have q54 := (plot_proof (fun (q53 : NSA.Obj.El q13.obj) => qi1) :);
                             have q55 := (@Plot.app _ _ _ _ _ _ _ _ q52 (fun (q53 : NSA.Obj.El q13.obj) => qi1) q54 :); have q56 := (@Plot.app _ _ _ _ _ _ _ _ q55 (fun (q23 : NSA.Obj.El q13.obj) => qi4) q24 :); have q58 := (plot_proof (fun
                             (q57 : NSA.Obj.El q13.obj) => qi2) :); have q59 := (@Plot.app _ _ _ _ _ _ _ _ q56 (fun (q57 : NSA.Obj.El q13.obj) => qi2) q58 :); have q60 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I U)) p q13 :);
                             have q61 := (Plot.app (Plot.app (@Scale.legal_mul G q13) q49) (Plot.app (Plot.app q59 q60) q47) :); (Plot.app q48 q61 :) :); have q64 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q63
                             (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => (variance fun j => F (point (q2 i) i_1 j)) - 100 * edge p fun j => F (point (q2 i) i_1 j)) q62 :);
                             (Plot.app q12 q64 :)
                           have q66 := @instHFiniteOfTestable _ qi3
                           have q67 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => (variance fun j => F
                             (point i i_1 j)) - 100 * edge p fun j => F (point i i_1 j)) q65
                           have q68 := @instHFiniteOfTestable _ qi1
                           let q69 := HDist.measure (HDist.unif U)
                           have q70 := @HMeasure.slim_of_testable _ q69 qi1
                           have q71 := @instModMassMeasure U G (HDist.unif U)
                           have q72 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q69) (fun i => ravg fun i_1 => (variance fun j => F (point i i_1 j)) - 100 * edge p fun j => F (point i i_1 j)) q67
                           have q120 := fun (q73 : Probe) (q74 : NSA.Obj.El q73.obj → NSA.Obj.El U) (q75 : Plot q74) => have q76 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q73 :); have q78 := (plot_proof (fun
                             (q77 : NSA.Obj.El q73.obj) => qi3) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q73) q76) (fun (q77 : NSA.Obj.El q73.obj) => qi3) q78 :); have q81 := (plot_proof (fun
                             (q80 : NSA.Obj.El q73.obj) => q66) :); have q82 := (@Plot.app _ _ _ _ _ _ _ _ q79 (fun (q80 : NSA.Obj.El q73.obj) => q66) q81 :); have q84 := (plot_proof (fun (q83 : NSA.Obj.El q73.obj) => qi4) :);
                             have q85 := (@Plot.app _ _ _ _ _ _ _ _ q82 (fun (q83 : NSA.Obj.El q73.obj) => qi4) q84 :); have q118 := (fun (q86 : Probe) (q87 : NSA.Obj.El (Arr q86.obj q73.obj)) (q88 : NSA.Obj.El q86.obj → NSA.Obj.El I)
                             (q89 : Plot q88) => have q90 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q86 :); have q91 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q86 :); have q92 := (Plot.app (Plot.app
                             (@legal_variance G kx C q86) q90) q91 :); have q94 := (plot_proof (fun (q93 : NSA.Obj.El q86.obj) => qi3) :); have q95 := (@Plot.app _ _ _ _ _ _ _ _ q92 (fun (q93 : NSA.Obj.El q86.obj) => qi3) q94 :);
                             have q97 := (plot_proof (fun (q96 : NSA.Obj.El q86.obj) => qi4) :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q95 (fun (q96 : NSA.Obj.El q86.obj) => qi4) q97 :); have q116 := (fun (q99 : Probe) (q100 : NSA.Obj.El
                             (Arr q99.obj q86.obj)) (q101 : NSA.Obj.El q99.obj → NSA.Obj.El I) (q102 : Plot q101) => have q105 := (fun (q103 : NSA.Obj.El q99.obj) => @ipair._proof_1 U (ProdObj I I) (q74 (ieval q87 (ieval q100 q103))) (ipair
                             (q88 (ieval q100 q103)) (q101 q103)) :); have q106 := (Plot.app (@legal_ieval_const q99.obj q86.obj q100 q99) (plot_id q99) :); have q107 := (Plot.app (@legal_ieval_const q86.obj q73.obj q87 q99) q106 :);
                             have q108 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q34 q99) (Plot.app (Plot.asLegal q75 q99) q107) :); have q111 := (fun (q109 : NSA.Obj.El q99.obj) => @ipair._proof_1 I I (q88
                             (ieval q100 q109)) (q101 q109) :); have q112 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q41 q99) (Plot.app (Plot.asLegal q89 q99) q106) :); have q113 := (Transfer.Prog.plot_push _
                             (fun ρ => ρ.1.2) q112 q102 :); have q114 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q88 (ieval q100 i)) (q101 i)) q108 (@Transfer.Prog.plot_read _ _ _ _ _ _ q111 q113) :);
                             (@Plot.app _ _ _ _ _ _ _ _ (l q99) (fun i => point (q74 (ieval q87 (ieval q100 i))) (q88 (ieval q100 i)) (q101 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q105 q114) :) :); have q117 := (@plot_fun q86 (fun i =>
                             NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point (q74 (ieval q87 i)) (q88 i) j)) q116 :);
                             (Plot.app q98 q117 :) :); have q119 := (@plot_fun q73 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q63 (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G)
                             (fun i i_1 => variance fun j => F (point (q74 i) i_1 j)) q118 :); (Plot.app q85 q119 :)
                           have q121 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => variance fun j => F
                             (point i i_1 j)) q120
                           have q122 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q69) (fun i => ravg fun i_1 => variance fun j => F (point i i_1 j)) q121
                           have q178 := fun (q123 : Probe) (q124 : NSA.Obj.El q123.obj → NSA.Obj.El U) (q125 : Plot q124) => have q126 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) I q123 :); have q128 := (plot_proof
                             (fun (q127 : NSA.Obj.El q123.obj) => qi3) :); have q129 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@legal_ravg.{0} G q123) q126) (fun (q127 : NSA.Obj.El q123.obj) => qi3) q128 :); have q131 := (plot_proof (fun
                             (q130 : NSA.Obj.El q123.obj) => q66) :); have q132 := (@Plot.app _ _ _ _ _ _ _ _ q129 (fun (q130 : NSA.Obj.El q123.obj) => q66) q131 :); have q134 := (plot_proof (fun (q133 : NSA.Obj.El q123.obj) => qi4) :);
                             have q135 := (@Plot.app _ _ _ _ _ _ _ _ q132 (fun (q133 : NSA.Obj.El q123.obj) => qi4) q134 :); have q176 := (fun (q136 : Probe) (q137 : NSA.Obj.El (Arr q136.obj q123.obj))
                             (q138 : NSA.Obj.El q136.obj → NSA.Obj.El I) (q139 : Plot q138) => have q140 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q136 :); have q141 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                             (GermKit.U.standard Type)) I q136 :); have q142 := (Plot.app (Plot.app (@legal_edge G kx C q136) q140) q141 :); have q143 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q136 :);
                             have q145 := (plot_proof (fun (q144 : NSA.Obj.El q136.obj) => qi3) :); have q146 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q142 q143) (fun (q144 : NSA.Obj.El q136.obj) => qi3) q145 :); have q148 := (plot_proof
                             (fun (q147 : NSA.Obj.El q136.obj) => qi1) :); have q149 := (@Plot.app _ _ _ _ _ _ _ _ q146 (fun (q147 : NSA.Obj.El q136.obj) => qi1) q148 :); have q151 := (plot_proof (fun (q150 : NSA.Obj.El q136.obj) =>
                             qi4) :); have q152 := (@Plot.app _ _ _ _ _ _ _ _ q149 (fun (q150 : NSA.Obj.El q136.obj) => qi4) q151 :); have q154 := (plot_proof (fun (q153 : NSA.Obj.El q136.obj) => qi2) :);
                             have q155 := (@Plot.app _ _ _ _ _ _ _ _ q152 (fun (q153 : NSA.Obj.El q136.obj) => qi2) q154 :); have q156 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I U)) p q136 :); have q174 := (fun (q157 : Probe)
                             (q158 : NSA.Obj.El (Arr q157.obj q136.obj)) (q159 : NSA.Obj.El q157.obj → NSA.Obj.El I) (q160 : Plot q159) => have q163 := (fun (q161 : NSA.Obj.El q157.obj) => @ipair._proof_1 U (ProdObj I I) (q124 (ieval q137
                             (ieval q158 q161))) (ipair (q138 (ieval q158 q161)) (q159 q161)) :); have q164 := (Plot.app (@legal_ieval_const q157.obj q136.obj q158 q157) (plot_id q157) :); have q165 := (Plot.app
                             (@legal_ieval_const q136.obj q123.obj q137 q157) q164 :); have q166 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q34 q157) (Plot.app (Plot.asLegal q125 q157) q165) :); have q169 := (fun
                             (q167 : NSA.Obj.El q157.obj) => @ipair._proof_1 I I (q138 (ieval q158 q167)) (q159 q167) :); have q170 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q33 q41 q157) (Plot.app
                             (Plot.asLegal q139 q157) q164) :); have q171 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) q170 q160 :); have q172 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q138 (ieval q158 i))
                             (q159 i)) q166 (@Transfer.Prog.plot_read _ _ _ _ _ _ q169 q171) :); (@Plot.app _ _ _ _ _ _ _ _ (l q157) (fun i => point (q124 (ieval q137 (ieval q158 i))) (q138 (ieval q158 i)) (q159 i))
                             (@Transfer.Prog.plot_read _ _ _ _ _ _ q163 q172) :) :); have q175 := (@plot_fun q136 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x =>
                             Flag.instLawSpace) (fun i j => F (point (q124 (ieval q137 i)) (q138 i) j)) q174 :); (Plot.app (Plot.app q155 q156) q175 :) :); have q177 := (@plot_fun q123 (fun i => NSA.Obj.El I) (fun i x => Scale.R G) q4 q63
                             (fun i => instLawElInternalSpaceDyn I) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i i_1 => edge p fun j => F (point (q124 i) i_1 j)) q176 :); (Plot.app q135 q177 :)
                           have q179 := @legal_fun (NSA.Obj.El U) (fun x => Scale.R G) q4 q63 (instLawElInternalSpaceDyn U) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => ravg fun i_1 => edge p fun j => F (point i i_1 j)) q178
                           have q180 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El U) ravg (instSummatorRElReval q69) (fun i => ravg fun i_1 => edge p fun j => F (point i i_1 j)) q179
                           have q181 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                           have q182 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q70 q71 _ (@instSupportSupp U q69)
                           have q183 := @Scale.instIsStrictOrderedRingR G
                           exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q72 (Sums.sub _ q122 (Sums.mul_left _ 100 q180)) True.intro q0)); intro; 
                                         (suffices q0 : (by rename_i qi1 qi2 qi3 qi4 _ _ qi5; exact (∀ (i : NSA.Obj.El I), @Eq (Scale.R G) (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (variance fun j => F (point qi5 i j)) (@HMul.hMul
                                                              (Scale.R G) (Scale.R G) (Scale.R G) _ (@OfNat.ofNat (Scale.R G) (nat_lit 100) (@instOfNatAtLeastTwo (Scale.R G) (nat_lit 100) _ price._proof_1)) (edge p fun j => F
                                                              (point qi5 i j)))) ((variance fun j => F (point qi5 i j)) - 100 * edge p fun j => F (point qi5 i j))) : Prop) from (by
                                             rename_i qi1 qi2 qi3 qi4 _ _ qi5
                                             set_option backward.isDefEq.respectTransparency false in
                                             let q4 := internalSpace Dyn
                                             have q20 := NSA.instAllLegalEl (fixed (Option ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2)))
                                             let q21 := Transfer.Prog.push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) U (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type)
                                               (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty U) (ProdObj I I)) qi5
                                             have q25 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                                             let q26 := Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty I) I
                                             have q48 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El I) (q3 : Plot q2) => have q5 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q1 :); have q6 := (@legal_auto _ _ _
                                               (NSA.instAllLegalEl (GermKit.U.standard Type)) I q1 :); have q7 := (Plot.app (Plot.app (@legal_variance G kx C q1) q5) q6 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ q7 (fun
                                               (q8 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => qi3)) :); have q11 := (plot_proof (fun (q10 : NSA.Obj.El q1.obj) => qi4) :);
                                               have q12 := (@Plot.app _ _ _ _ _ _ _ _ q9 (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :); have q32 := (fun (q13 : Probe) (q14 : NSA.Obj.El (Arr q13.obj q1.obj))
                                               (q15 : NSA.Obj.El q13.obj → NSA.Obj.El I) (q16 : Plot q15) => have q19 := (fun (q17 : NSA.Obj.El q13.obj) => @ipair._proof_1 U (ProdObj I I) qi5 (ipair (q2 (ieval q14 q17)) (q15 q17)) :);
                                               have q24 := (fun (q22 : NSA.Obj.El q13.obj) => @ipair._proof_1 I I (q2 (ieval q14 q22)) (q15 q22) :); have q27 := (Plot.app (@legal_ieval_const q13.obj q1.obj q14 q13) (plot_id q13) :);
                                               have q28 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q25 q26 q13) (Plot.app (Plot.asLegal q3 q13) q27) :); have q29 := (Transfer.Prog.plot_push _ (fun ρ =>
                                               ρ.1.2) q28 q16 :); have q30 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q2 (ieval q14 i)) (q15 i)) (@legal_auto _ _ _ q20 q21 q13)
                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q24 q29) :); (@Plot.app _ _ _ _ _ _ _ _ (l q13) (fun i => point qi5 (q2 (ieval q14 i)) (q15 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q30) :) :);
                                               have q33 := (@plot_fun q1 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point qi5
                                               (q2 i) j)) q32 :); have q34 := (Plot.app (@Scale.legal_sub G q1) (Plot.app q12 q33) :); have q35 := (Plot.app (@Scale.legal_mul G q1) (@legal_auto _ _ _ (Scale.instAllLegalR G) 100 q1) :);
                                               have q36 := (Plot.app (Plot.app (@legal_edge G kx C q1) q5) q6 :); have q37 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) U q1 :); have q38 := (@Plot.app _ _ _ _ _ _ _ _
                                               (Plot.app q36 q37) (fun (q8 : NSA.Obj.El q1.obj) => qi3) (plot_proof (fun (q8 : NSA.Obj.El q1.obj) => qi3)) :); have q40 := (plot_proof (fun (q39 : NSA.Obj.El q1.obj) => qi1) :);
                                               have q41 := (@Plot.app _ _ _ _ _ _ _ _ q38 (fun (q39 : NSA.Obj.El q1.obj) => qi1) q40 :); have q42 := (@Plot.app _ _ _ _ _ _ _ _ q41 (fun (q10 : NSA.Obj.El q1.obj) => qi4) q11 :);
                                               have q44 := (plot_proof (fun (q43 : NSA.Obj.El q1.obj) => qi2) :); have q45 := (@Plot.app _ _ _ _ _ _ _ _ q42 (fun (q43 : NSA.Obj.El q1.obj) => qi2) q44 :); have q46 := (@legal_auto _ _ _
                                               (NSA.instAllLegalEl (Net I U)) p q1 :); (Plot.app q34 (Plot.app q35 (Plot.app (Plot.app q45 q46) q33)) :)
                                             let q49 := Space.witness q4
                                             have q50 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => (variance fun j => F
                                               (point qi5 i j)) - 100 * edge p fun j => F (point qi5 i j)) q48
                                             have q51 := @instHFiniteOfTestable _ qi3
                                             let q52 := HDist.measure (HDist.unif I)
                                             have q53 := @HMeasure.slim_of_testable _ q52 qi3
                                             have q54 := @instModMassMeasure I G (HDist.unif I)
                                             have q55 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q52) (fun i => (variance fun j => F (point qi5 i j)) - 100 * edge p fun j => F (point qi5 i j)) q50
                                             have q85 := fun (q56 : Probe) (q57 : NSA.Obj.El q56.obj → NSA.Obj.El I) (q58 : Plot q57) => have q59 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q56 :); have q60 := (@legal_auto _ _ _
                                               (NSA.instAllLegalEl (GermKit.U.standard Type)) I q56 :); have q61 := (Plot.app (Plot.app (@legal_variance G kx C q56) q59) q60 :); have q63 := (plot_proof (fun (q62 : NSA.Obj.El q56.obj) =>
                                               qi3) :); have q64 := (@Plot.app _ _ _ _ _ _ _ _ q61 (fun (q62 : NSA.Obj.El q56.obj) => qi3) q63 :); have q66 := (plot_proof (fun (q65 : NSA.Obj.El q56.obj) => qi4) :);
                                               have q67 := (@Plot.app _ _ _ _ _ _ _ _ q64 (fun (q65 : NSA.Obj.El q56.obj) => qi4) q66 :); have q83 := (fun (q68 : Probe) (q69 : NSA.Obj.El (Arr q68.obj q56.obj))
                                               (q70 : NSA.Obj.El q68.obj → NSA.Obj.El I) (q71 : Plot q70) => have q74 := (fun (q72 : NSA.Obj.El q68.obj) => @ipair._proof_1 U (ProdObj I I) qi5 (ipair (q57 (ieval q69 q72)) (q70 q72)) :);
                                               have q77 := (fun (q75 : NSA.Obj.El q68.obj) => @ipair._proof_1 I I (q57 (ieval q69 q75)) (q70 q75) :); have q78 := (Plot.app (@legal_ieval_const q68.obj q56.obj q69 q68) (plot_id q68) :);
                                               have q79 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q25 q26 q68) (Plot.app (Plot.asLegal q58 q68) q78) :); have q80 := (Transfer.Prog.plot_push _ (fun ρ =>
                                               ρ.1.2) q79 q71 :); have q81 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q57 (ieval q69 i)) (q70 i)) (@legal_auto _ _ _ q20 q21 q68)
                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q77 q80) :); (@Plot.app _ _ _ _ _ _ _ _ (l q68) (fun i => point qi5 (q57 (ieval q69 i)) (q70 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q81) :) :);
                                               have q84 := (@plot_fun q56 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I) (fun i x => Flag.instLawSpace) (fun i j => F (point qi5
                                               (q57 i) j)) q83 :); (Plot.app q67 q84 :)
                                             have q86 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => variance fun j => F
                                               (point qi5 i j)) q85
                                             have q87 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q52) (fun i => variance fun j => F (point qi5 i j)) q86
                                             have q125 := fun (q88 : Probe) (q89 : NSA.Obj.El q88.obj → NSA.Obj.El I) (q90 : Plot q89) => have q91 := (@legal_auto _ _ _ (@Obj.instAllLegal G kx C) V q88 :); have q92 := (@legal_auto _ _ _
                                               (NSA.instAllLegalEl (GermKit.U.standard Type)) I q88 :); have q93 := (Plot.app (Plot.app (@legal_edge G kx C q88) q91) q92 :); have q94 := (@legal_auto _ _ _ (NSA.instAllLegalEl
                                               (GermKit.U.standard Type)) U q88 :); have q96 := (plot_proof (fun (q95 : NSA.Obj.El q88.obj) => qi3) :); have q97 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q93 q94) (fun
                                               (q95 : NSA.Obj.El q88.obj) => qi3) q96 :); have q99 := (plot_proof (fun (q98 : NSA.Obj.El q88.obj) => qi1) :); have q100 := (@Plot.app _ _ _ _ _ _ _ _ q97 (fun (q98 : NSA.Obj.El q88.obj) =>
                                               qi1) q99 :); have q102 := (plot_proof (fun (q101 : NSA.Obj.El q88.obj) => qi4) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ q100 (fun (q101 : NSA.Obj.El q88.obj) => qi4) q102 :);
                                               have q105 := (plot_proof (fun (q104 : NSA.Obj.El q88.obj) => qi2) :); have q106 := (@Plot.app _ _ _ _ _ _ _ _ q103 (fun (q104 : NSA.Obj.El q88.obj) => qi2) q105 :);
                                               have q107 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Net I U)) p q88 :); have q123 := (fun (q108 : Probe) (q109 : NSA.Obj.El (Arr q108.obj q88.obj)) (q110 : NSA.Obj.El q108.obj → NSA.Obj.El I)
                                               (q111 : Plot q110) => have q114 := (fun (q112 : NSA.Obj.El q108.obj) => @ipair._proof_1 U (ProdObj I I) qi5 (ipair (q89 (ieval q109 q112)) (q110 q112)) :); have q117 := (fun
                                               (q115 : NSA.Obj.El q108.obj) => @ipair._proof_1 I I (q89 (ieval q109 q115)) (q110 q115) :); have q118 := (Plot.app (@legal_ieval_const q108.obj q88.obj q109 q108) (plot_id q108) :);
                                               have q119 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2) (@legal_auto _ _ _ q25 q26 q108) (Plot.app (Plot.asLegal q90 q108) q118) :); have q120 := (Transfer.Prog.plot_push _ (fun ρ =>
                                               ρ.1.2) q119 q111 :); have q121 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2) _ _ (fun i => ipair (q89 (ieval q109 i)) (q110 i)) (@legal_auto _ _ _ q20 q21 q108)
                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q117 q120) :); (@Plot.app _ _ _ _ _ _ _ _ (l q108) (fun i => point qi5 (q89 (ieval q109 i)) (q110 i))
                                               (@Transfer.Prog.plot_read _ _ _ _ _ _ q114 q121) :) :); have q124 := (@plot_fun q88 (fun i => NSA.Obj.El I) (fun i x => Obj.Flag V) q4 (Flag.space C) (fun i => instLawElInternalSpaceDyn I)
                                               (fun i x => Flag.instLawSpace) (fun i j => F (point qi5 (q89 i) j)) q123 :); (Plot.app (Plot.app q106 q107) q124 :)
                                             have q126 := @legal_fun (NSA.Obj.El I) (fun x => Scale.R G) q4 q49 (instLawElInternalSpaceDyn I) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => edge p fun j => F
                                               (point qi5 i j)) q125
                                             have q127 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El I) ravg (instSummatorRElReval q52) (fun i => edge p fun j => F (point qi5 i j)) q126
                                             have q128 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                             have q129 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q53 q54 _ (@instSupportSupp I q52)
                                             have q130 := @Scale.instIsStrictOrderedRingR G
                                             exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ q55 (Sums.sub _ q87 (Sums.mul_left _ 100 q127)) True.intro q0)); intro; rfl
  rw [eq]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5 qi6
   have q2 := @testable_prod _ _ qi1 (@testable_prod _ _ qi3 qi3)
   have q3 := @instNonemptyElProdObj _ _ qi2 (@instNonemptyElProdObj _ _ qi4 qi4)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10)
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
   have q6 := @instHFiniteOfTestable _ qi1
   have q7 := @instHFiniteOfTestable _ qi3
   let q8 := ravg fun u => ravg fun i => edge p fun j => F (point u i j)
   let q9 := 100 * q8
   have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3999998)
   have q11 := @Scale.instSmallFixedOfFinite ⊥ _ Bool.instFinite
   have q12 := @testable_prod _ _ (@Scale.instTestableOfSmallBot _ q11) (@Scale.instTestableOfSmallBot _ q11)
   have q13 := @testable_prod _ _ qi5 q12
   have q14 := @instNonemptyHy _ (@instNonemptyOfInhabited Bool instInhabitedBool)
   have q15 := @instNonemptyElProdObj _ _ qi6 (@instNonemptyElProdObj _ _ q14 q14)
   let q16 := edge (move p c) F
   let q17 := 4000000 * q16
   let q18 := 12 * (land F - q9) + q17
   have q20 := @Scale.instIsStrictOrderedRingR G
   let q21 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q20 }
   let q22 := variance F - q18
   let q23 := max q22 0
   let q24 := Tropic.Step.zero q21
   let q25 := Tropic.Op.sub q21 q23 q24
   let q26 := max (air F - 100 * sky F c) 0
   have q27 := Tropic.Op.scaleMul q21 100 q8 q9 1 100 rfl (Tropic.Op.castRow q21 100)
   let q28 := Tropic.Step.one q21
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
   have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   let q31 := 4 * turn F p
   let q32 := Tropic.Op.sub q21 q8 (6 * air F + q31)
   have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q34 := 2 * turn F p
   let q35 := 12 * land F
   have q36 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 62)
   let q37 := 64 * swap F
   let q38 := Tropic.Op.sub q21 (variance F) (q35 + q37 + 2 * air F)
   let q39 : (Tropic.Basis q21) := { base := 26084123, env := Tropic.fork q21 18 (Tropic.fork q21 8 (Tropic.fork q21 3 (Tropic.fork q21 1 (Tropic.fork q21 0 (fun h => q26) fun h => q28) (Tropic.fork q21 2 (fun h => q23) fun h => q25))
                                       (Tropic.fork q21 5 (Tropic.fork q21 4 (fun h => q9) fun h => q8) (Tropic.fork q21 6 (fun h => land F - q9) (Tropic.fork q21 7 (fun h => land F) fun h => 12 * (land F - q9))))) (Tropic.fork q21 13
                                       (Tropic.fork q21 10 (Tropic.fork q21 9 (fun h => q17) fun h => q16) (Tropic.fork q21 11 (fun h => q18) (Tropic.fork q21 12 (fun h => q22) fun h => variance F))) (Tropic.fork q21 15 (Tropic.fork q21 14
                                       (fun h => Tropic.Op.sub q21 q23 q22) fun h => q24) (Tropic.fork q21 16 (fun h => 100 * sky F c) (Tropic.fork q21 17 (fun h => sky F c) fun h => air F - 100 * sky F c))))) (Tropic.fork q21 27
     (Tropic.fork q21 22 (Tropic.fork q21 20 (Tropic.fork q21 19 (fun h => air F) fun h => Tropic.Op.sub q21 q26 (air F - 100 * sky F c)) (Tropic.fork q21 21 (fun h => 6 * air F) fun h => q31)) (Tropic.fork q21 24 (Tropic.fork q21 23
     (fun h => turn F p) fun h => 6 * air F + q31) (Tropic.fork q21 25 (fun h => q32) (Tropic.fork q21 26 (fun h => 4 * q16) fun h => swap F)))) (Tropic.fork q21 32 (Tropic.fork q21 29 (Tropic.fork q21 28 (fun h => sky F c + swap F)
     fun h => q34) (Tropic.fork q21 30 (fun h => sky F c + swap F + q34) (Tropic.fork q21 31 (fun h => Tropic.Op.sub q21 (4 * q16) (sky F c + swap F + q34)) fun h => q35))) (Tropic.fork q21 34 (Tropic.fork q21 33 (fun h => q37) fun h =>
     q35 + q37) (Tropic.fork q21 35 (fun h => 2 * air F) (Tropic.fork q21 36 (fun h => q35 + q37 + 2 * air F) fun h => q38))))) }
   have q40 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q21 q39 4 q9 26084123 rfl rfl) _ _ (Tropic.spot_intro q21 q39 5 q8 26084123 rfl rfl) _ _ q27
   have q41 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) 12
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 6 _ 26084123 rfl rfl) q9 _ (Tropic.spot_intro q21 q39 4 q9 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 7 _ 26084123 rfl rfl) (@Tropic.Op.subRow q21 _ q9)) 12) _ (@Tropic.Lin.rscale q21 q39 _ _ (@Tropic.spot_intro q21 q39 8 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 6 _ 26084123 rfl rfl) 1 12
     (@Tropic.Op.scaleMul q21 _ _ _ 1 12 rfl (@Tropic.Op.castRow q21 12)))
   have q43 := Tropic.spot_intro q21 q39 10 q16 26084123 rfl rfl
   have q44 := Tropic.Op.scaleMul q21 4000000 q16 q17 1 4000000 rfl (Tropic.Op.castRow q21 4000000)
   have q45 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q21 q39 9 q17 26084123 rfl rfl) _ _ q43 _ _ q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 8 _ 26084123 rfl rfl) q17 _ (Tropic.spot_intro q21 q39 9 q17 26084123 rfl rfl) q18 _
     (@Tropic.spot_intro q21 q39 11 q18 26084123 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 q22 _ (@Tropic.spot_intro q21 q39 12 q22 26084123 rfl rfl) q18 _
     (@Tropic.spot_intro q21 q39 11 q18 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 13 _ 26084123 rfl rfl) (@Tropic.Op.subRow q21 _ q18)))
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q42) _ (Tropic.Lin.rzPlus _ _ _ q45 _ q46)
   have q48 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.rscale q21 q39 _ _ (@Tropic.spot_intro q21 q39 16 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 17 _ 26084123 rfl rfl) 1 100
     (@Tropic.Op.scaleMul q21 _ _ _ 1 100 rfl (Tropic.Op.castRow q21 100)))) 7202
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 q25 _ (@Tropic.spot_intro q21 q39 3 q25 26084123 rfl rfl) q24 _ (@Tropic.spot_intro q21 q39 15 q24 26084123 rfl rfl) q23 _
     (@Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl) (@Tropic.Op.subRow q21 q23 q24))) _ q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 14 _ 26084123 rfl rfl) q22 _ (@Tropic.spot_intro q21 q39 12 q22 26084123 rfl rfl) q23 _ (@Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl)
     (@Tropic.Op.subRow q21 q23 q22)) _ q49
   have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 20 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 18 _ 26084123 rfl rfl) q26 _
     (@Tropic.spot_intro q21 q39 0 q26 26084123 rfl rfl) (@Tropic.Op.subRow q21 q26 _))) 7202
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 18 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 16 _ 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 19 _ 26084123 rfl rfl) (@Tropic.Op.subRow q21 _ _)) 7202) _ q51
   have q53 := Tropic.spot_intro q21 q39 21 (6 * air F) 26084123 rfl rfl
   have q54 := Tropic.spot_intro q21 q39 19 (air F) 26084123 rfl rfl
   have q55 := Tropic.Op.scaleMul q21 6 (air F) (6 * air F) 1 6 rfl (Tropic.Op.castRow q21 6)
   have q56 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q53 _ _ q54 _ _ q55)
   have q57 := Tropic.spot_intro q21 q39 22 q31 26084123 rfl rfl
   have q58 := Tropic.spot_intro q21 q39 23 (turn F p) 26084123 rfl rfl
   have q59 := Tropic.Op.scaleMul q21 4 (turn F p) q31 1 4 rfl (Tropic.Op.castRow q21 4)
   have q60 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q57 _ _ q58 _ _ q59)
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q56 1200) _ (Tropic.Lin.rzTimes _ _ _ q60 1200)
   have q62 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q61)
   have q63 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.rscale q21 q39 _ _ (@Tropic.spot_intro q21 q39 26 _ 26084123 rfl rfl) q16 _ q43 1 4 (@Tropic.Op.scaleMul q21 _ q16 _ 1 4 rfl
     (Tropic.Op.castRow q21 4)))) 1000000
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q21 q39 _ (@Tropic.Lin.radd q21 q39 q32 _ (@Tropic.spot_intro q21 q39 25 q32 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 24 _ 26084123 rfl rfl) q8 _
     (Tropic.spot_intro q21 q39 5 q8 26084123 rfl rfl) (@Tropic.Op.subRow q21 q8 _)) 1200) _ q63
   have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ q53 q31 _ q57 _ _ (@Tropic.spot_intro q21 q39 24 _ 26084123 rfl rfl) rfl) 1200) _ q64
   have q66 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 17 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 27 _ 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 28 _ 26084123 rfl rfl) rfl)) 1000000
   have q67 := Tropic.spot_intro q21 q39 29 q34 26084123 rfl rfl
   have q68 := Tropic.Op.scaleMul q21 2 (turn F p) q34 1 2 rfl (Tropic.Op.castRow q21 2)
   have q69 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rscale _ _ _ _ q67 _ _ q58 _ _ q68) 1000000
   have q70 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 28 _ 26084123 rfl rfl) q34 _ q67 _ _ (@Tropic.spot_intro q21 q39 30 _ 26084123 rfl rfl) rfl)) 1000000
   have q71 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzPlus _ _ _ q69 _ q70)
   have q72 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 31 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 30 _ 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 26 _ 26084123 rfl rfl) (@Tropic.Op.subRow q21 _ _))) 1000000
   have q73 := Tropic.spot_intro q21 q39 32 q35 26084123 rfl rfl
   have q74 := Tropic.spot_intro q21 q39 7 (land F) 26084123 rfl rfl
   have q75 := Tropic.Op.scaleMul q21 12 (land F) q35 1 12 rfl (Tropic.Op.castRow q21 12)
   have q76 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q73 _ _ q74 _ _ q75)
   have q77 := Tropic.spot_intro q21 q39 33 q37 26084123 rfl rfl
   have q78 := Tropic.spot_intro q21 q39 27 (swap F) 26084123 rfl rfl
   have q79 := Tropic.Op.scaleMul q21 64 (swap F) q37 1 64 rfl (Tropic.Op.castRow q21 64)
   have q80 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q77 _ _ q78 _ _ q79)
   have q81 := Tropic.Lin.rzPlus _ _ _ q72 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q80)
   have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q21 q39 q35 _ q73 q37 _ q77 _ _ (@Tropic.spot_intro q21 q39 34 _ 26084123 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.rscale q21 q39 _ _
     (@Tropic.spot_intro q21 q39 35 _ 26084123 rfl rfl) _ _ q54 1 2 (@Tropic.Op.scaleMul q21 _ _ _ 1 2 rfl (Tropic.Op.castRow q21 2))))
   have q83 := Tropic.Lin.rzPlus _ _ _ q82 _ (@Tropic.Lin.rzPlus q21 q39 _ (@Tropic.Lin.radd q21 q39 _ _ (@Tropic.spot_intro q21 q39 34 _ 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 35 _ 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 36 _ 26084123 rfl rfl) rfl) _ (@Tropic.Lin.radd q21 q39 q38 _ (@Tropic.spot_intro q21 q39 37 q38 26084123 rfl rfl) _ _ (@Tropic.spot_intro q21 q39 36 _ 26084123 rfl rfl) _ _
     (@Tropic.spot_intro q21 q39 13 _ 26084123 rfl rfl) (@Tropic.Op.subRow q21 _ _)))
   have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q65 _ q71) _ (Tropic.Lin.rzPlus _ _ _ q81 _ q83)
   have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q47 _ q62) _ q84
   have q86 := Tropic.spot_intro q21 q39 15 q24 26084123 rfl rfl
   have q87 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q24)
   have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q85) (Tropic.Pack.spot (Nat.pow 26084123 15)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q86 q87)
   let q91 := Tropic.Step.two q21
   have q92 := Tropic.Lin.ofZero _ _ false q23 _ (@Tropic.Lin.rzNeg q21 q39 _ (@Tropic.Lin.radd q21 q39 q25 _ (@Tropic.spot_intro q21 q39 3 q25 26084123 rfl rfl) q24 _ q86 q23 _ (Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl)
     (@Tropic.Op.subRow q21 q23 q24)))
   have q93 := Tropic.Lin.ofGood _ _ false q23 false _ _ q86 rfl
   have q98 := @Iff.mp _ (¬Tropic.Cmp q21 d q28 q26) (@Iff.refl _) a
   have q106 := Tropic.spot_intro q21 q39 17 (sky F c) 26084123 rfl rfl
   have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 17)) (Tropic.Lin.ofGood _ _ true q25 false _ _ q106 u) 279800
   have q111 := Tropic.Lin.ofGood _ _ true q25 false _ _ (@Tropic.spot_intro q21 q39 20 _ 26084123 rfl rfl) (@Tropic.Op.maxX q21 _ q24)
   have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 20)) q111 7202
   have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 27)) (Tropic.Lin.ofGood _ _ true q25 false _ _ q78 s) 999936
   have q114 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 23)) (Tropic.Lin.ofGood _ _ true q25 false _ _ q58 t) 1995200
   have q115 := Tropic.Lin.plus _ _ _ _ _ q112 _ (Tropic.Lin.plus _ _ _ _ _ q113 _ q114)
   have q116 := Tropic.spot_intro q21 q39 25 q32 26084123 rfl rfl
   have q117 := @Iff.mp _ (Tropic.Good q21 true true q32) (@Tropic.Op.leSub q21 q8 _) (@leak _ _ _ _ _ _ qi1 qi2 qi3 qi4 _ p l)
   have q118 := Tropic.Lin.times q21 q39 true q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 25))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q116 q117) 1200
   have q119 := Tropic.spot_intro q21 q39 31 (Tropic.Op.sub q21 (4 * q16) (sky F c + swap F + q34)) 26084123 rfl rfl
   have q120 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q21 _ _) (@cost G kx C V U I J qi1 qi2 qi3 qi4 qi5 qi6 F p c l))
   have q121 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 31)) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q119 q120) 1000000
   have q122 := Tropic.spot_intro q21 q39 37 q38 26084123 rfl rfl
   have q123 := @Iff.mp _ (Tropic.Good q21 true true q38) (@Tropic.Op.leSub q21 _ _) (@split _ _ _ _ _ _ qi1 qi2 qi3 qi4 _ l)
   have q124 := Tropic.Lin.plus q21 q39 true q25 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 31)) 1000000) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 37))) (Tropic.Lin.ofGood _ _ _ q25 _ _ _ q122 q123)
   have q125 := Tropic.Lin.plus _ _ _ _ _ q115 _ (Tropic.Lin.plus _ _ _ _ _ q118 _ q124)
   have q137 := Tropic.checked q21 q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 26084123 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 2)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 26084123 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 3))))))) 26084123 rfl rfl
   have q139 := fun (q1 : ¬AlmostLE d (variance F) q18) => have q97 := (fun (q96 : ¬Tropic.Cmp q21 d q28 q23) => q1 (@Iff.mpr _ _ (@Iff.refl _) q96) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q97)
     (Tropic.Step.cmp_z _ _ _ _ q98) :); have q101 := (fun (q90 : ¬Tropic.Cmp q21 q91 q23 q25) => have q94 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q21 q39 3 q25 26084123 rfl rfl) q90 :);
     have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 26084123 15)) q93 (Tropic.Pack.spot (Nat.pow 26084123 3)) q94 :); (Tropic.Lin.finish q21 q39 false q23 false (Tropic.Pack.spot (Nat.pow 26084123 2))
     (Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 3)) (Tropic.Pack.spot (Nat.pow 26084123 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 26084123 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 15)) (Tropic.Pack.spot (Nat.pow 26084123 3)))) (Tropic.Lin.plus _ _ _ _ _ q92 _ q95) 0
     (@Tropic.checked q21 q39 _ 26084123 rfl rfl) q99 :) :); have q103 := (fun (q89 : ¬Tropic.Good q21 false false (Tropic.Op.sub q21 q23 q22)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q99
     (Tropic.Op.maxComp q21 q22 q24 q89) :); have q104 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q103) :); have q105 := (Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q21 q39 14 _ 26084123 rfl rfl) q104 :);
     have q130 := (fun (q127 : Tropic.Good q21 true true q25) => have q128 := (Tropic.Step.sign_zero _ q25 (Tropic.Op.maxY q21 q22 q24) q127 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q99 q128 :) :);
     have q132 := (fun (q19 : ¬Tropic.Promo q21 true q25 q26) => have q108 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q21 q39 0 q26 26084123 rfl rfl) q19 :); have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 26084123 0))) q108 7202 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 14))) q105 _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q109) :);
     have q126 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q110) _ q125 :); (Tropic.Lin.finish q21 q39 true q25 true (Tropic.Pack.spot (Nat.pow 26084123 3)) (@Tropic.spot_intro q21 _ 3 q25 26084123 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 26084123 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 5)) 100)))) 12) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 6))
     (Tropic.Pack.spot (Nat.pow 26084123 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 7)))) 12) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 26084123 6)) 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 10)) 4000000)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 8)) (Tropic.Pack.spot (Nat.pow 26084123 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 11))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 12)) (Tropic.Pack.spot (Nat.pow 26084123 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 14)) (Tropic.Pack.spot (Nat.pow 26084123 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 3)) (Tropic.Pack.spot (Nat.pow 26084123 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 2))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 26084123 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 17)) 100)))) 7202))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 26084123 18)) (Tropic.Pack.spot (Nat.pow 26084123 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 19)))) 7202) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 26084123 20)) (Tropic.Pack.spot (Nat.pow 26084123 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 0))))) 7202)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 21)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 19)) 6)))) 1200) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 26084123 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 23)) 4)))) 1200))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 21)) (Tropic.Pack.spot (Nat.pow 26084123 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 24)))) 1200) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 25)) (Tropic.Pack.spot (Nat.pow 26084123 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 5)))) 1200) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 26)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 10)) 4)))) 1000000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 17)) (Tropic.Pack.spot (Nat.pow 26084123 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 28))))) 1000000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 23)) 2))) 1000000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 26084123 28)) (Tropic.Pack.spot (Nat.pow 26084123 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 30))))) 1000000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 31)) (Tropic.Pack.spot (Nat.pow 26084123 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 26))))) 1000000) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 32)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 7)) 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 26084123 33)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 27)) 64)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 26084123 32)) (Tropic.Pack.spot (Nat.pow 26084123 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 34)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 35)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 19)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 34)) (Tropic.Pack.spot (Nat.pow 26084123 35)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 36)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 26084123 37)) (Tropic.Pack.spot (Nat.pow 26084123 36))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 26084123 13))))))))) (Tropic.Pack.spot (Nat.pow 26084123 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 14))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 17)) 279800)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 0))) 7202)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 20)) 7202) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 26084123 27)) 999936) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 23)) 1995200))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 25))) 1200)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 26084123 31)) 1000000) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 26084123 37))))))) q126 0 (@Tropic.checked q21 q39 _ 26084123 rfl rfl) q130 :) :);
     have q133 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q132) :); have q134 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q101) q99 :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q21 q39 1 q28 26084123 rfl rfl) _ _ (Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl) (Classical.byContradiction q97) (Tropic.Step.cmp_z _ _ _ _ q98) (Tropic.Mag.rootMark q21 d) :);
     have q136 := (Tropic.Mag.plus _ _ _ _ q135 _ (@Tropic.Mag.plus q21 q39 d _ (@Tropic.Mag.weak q21 q39 d q91 q23 _ (Tropic.spot_intro q21 q39 2 q23 26084123 rfl rfl) q25 _ (Tropic.spot_intro q21 q39 3 q25 26084123 rfl rfl)
     (Classical.byContradiction q101) q99 (@Tropic.Mag.twoMark q21 d)) _ (@Tropic.Mag.weak q21 q39 d q91 q25 _ (Tropic.spot_intro q21 q39 3 q25 26084123 rfl rfl) q26 _ (Tropic.spot_intro q21 q39 0 q26 26084123 rfl rfl) q133 q134
     (@Tropic.Mag.twoMark q21 d))) :); have q138 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q21 q39 0 q26 26084123 rfl rfl) _ _ (Tropic.spot_intro q21 q39 1 q28 26084123 rfl rfl) q98
     (Tropic.Step.cmp_link _ q91 _ _ q133 q134) _ q136 q137 :); (Tropic.Mag.finish _ _ q138 :)
   exact Classical.byContradiction q139)

end Zig
end OAI.NumberTheory.EllipticRank.SAM

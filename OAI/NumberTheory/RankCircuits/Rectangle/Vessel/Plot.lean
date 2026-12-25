-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Ink
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Draw

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

/-- Coordinate calculus. -/
structure Plot (X Y : z.Stage) (f : X.obj ⟶ₕ Y.obj) (K L M N : z.soil p) (r : z.Pen p) :
    Prop where
  paints : Paints X Y f M r
  source : Fits X K L
  target : Fits Y M N
  low : r.Sends K M
  high : r.Sends L N

variable {f g : X.obj ⟶ₕ Y.obj} {r s : z.Pen p}

lemma plot_render {flag : Prop} {ok}
    (on : flag) (hp : z.Has p) (low : r.Sends K M) (high : r.Sends L N) :
    Plot X Y (render flag X Y K L M N r ok) K L M N r :=
  ⟨paints_render on hp low high, (ok on hp).1, (ok on hp).2.fits,low,high⟩

lemma Fits.idPlot (h : Fits X K L) :
    Plot X X (Hom.id _) K L K L 1 :=
  ⟨h.paints_id,h,h,Rod.sends_one.mpr le_rfl,Rod.sends_one.mpr le_rfl⟩

namespace Plot
variable (h : Plot X Y f K L M N r)
include h

lemma comp {g : Z.obj ⟶ₕ X.obj} (k : Plot Z X g P Q K L s) :
    Plot Z Y (f.comp g) P Q M N (r*s) :=
  ⟨h.paints.comp k.paints h.low,k.source,h.target,h.low.mul k.low,h.high.mul k.high⟩

lemma add (k : Plot X Y g K L M N s) :
    Plot X Y (f+g) K L M N (r+s) :=
  ⟨h.paints.add k.paints h.target,h.source,h.target,h.low.add k.low,h.high.add k.high⟩

lemma eq (k : Plot X Y g K L M N s) (e : r = s) : f = g :=
  h.paints.eq_same k.paints h.target e

lemma eq_of (k : Plot X Y g K L M N s) (e : (r-s).Sends L M) : f = g :=
  h.paints.eq_of k.paints h.source h.target e

lemma range (source : Model X K L) (target : Model Y M N) :
    Marks Y f.range (M ⊔ r.send L) :=
  h.paints.range source target h.low h.high

lemma surj (source : Model X K L) (target : Model Y M N) (onto : N ≤ M ⊔ r.send L) :
    f.Surjective :=
  h.paints.surj source target h.low h.high onto

lemma congr (e : (r-s).Sends L M) : Plot X Y f K L M N s :=
  ⟨h.paints.congr h.source e,h.source,h.target,by
     have := h.low.sub (e.on h.source.le); rwa [show r-(r-s)=s by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                                                     (capture_4 : Type) {r s : Atlas.Rod (capture_3 p) capture_4 capture_4}, Atlas.Rod.sub r (Atlas.Rod.sub r s) = s from (by
                                                                      set_option backward.isDefEq.respectTransparency false in
                                                                      rename_i qi1 _
                                                                      let q4 := z.toParams
                                                                      let q18 := atlases q4
                                                                      let q19 := maps q4
                                                                      let q22 := q4.L
                                                                      let q34 := rods q4 p q22 q22
                                                                      have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _
                                                                        (fun ρ => StationField) (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q71 := (fun (q5 : ShelfModel.Sample → Nat.Primes)
                                                                        (q6 : Rep q1 p q5) => have q69 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q67 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                        (fixed ℝ) _ q4.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q66 := (fun
                                                                        (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                                                        have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                        (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :);
                                                                        have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _
                                                                        (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q64 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) =>
                                                                        have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q27 q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                        (GermKit.U.standard Type) _ q22 _ q20 q28 q21 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q29 :);
                                                                        have q63 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Rod (q16 (q31.run i) (q5 (q15.run (q31.run i)))) (q20 (q31.run i)) (q20 (q31.run i)))
                                                                        (q33 : Rep q31.stage r q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q31.run i)))
                                                                        (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                        Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q6 q15) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                        (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q31.run i))) q36 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                        (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q31.run i))) q37 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q31) :); have q39 := (Transfer.Prog.models_push _
                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q38 (@Rep.reidx _ q18 _ q19 q16 q17 q31) :);
                                                                        have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run i)) q39 (@Rep.reidx _ _ _ _ q20 q21 q31) :);
                                                                        have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run i)) q40 (@Rep.reidx _ _ _ _ q20 q21 q31) :);
                                                                        have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q41 :); have q62 := (fun (q43 : Reidx q31.stage)
                                                                        (q44 : (i : ShelfModel.Sample) → Atlas.Rod (q16 (q31.run (q43.run i)) (q5 (q15.run (q31.run (q43.run i))))) (q20 (q31.run (q43.run i))) (q20 (q31.run (q43.run i))))
                                                                        (q45 : Rep q43.stage s q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q31.run
                                                                        (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q31) q43) :);
                                                                        have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q31.run (q43.run i)))) q46 (Rep.reidx (Rep.reidx
                                                                        (Rep.reidx q6 q15) q31) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q31.run (q43.run i)))) q47
                                                                        (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q31) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9
                                                                        (q15.run (q31.run (q43.run i)))) q48 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q31) q43) :); have q50 := (Transfer.Prog.models_push _
                                                                        (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q43.run i))) q49 (@Rep.reidx _ q18 _ q19 _
                                                                        (@Rep.reidx _ q18 _ q19 q16 q17 q31) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run
                                                                        (q43.run i))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q31) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                        (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run (q43.run i))) q51 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q31) q43) :);
                                                                        have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q34 _ r _ (fun i => q32 (q43.run i)) q52
                                                                        (@Rep.reidx _ q34 _ r q32 q33 q43) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.instSub._proof_1 qi1 q4 p q22 q22 r s) _
                                                                        (@Transfer.Prog.models_push _ _ _ q34 _ s _ q44 q53 q45) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod
                                                                        (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2) q34 _ (r - s) _ (fun i => Atlas.Rod.sub (q32 (q43.run i)) (q44 i)) q53 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                        (@Rod.instSub._proof_1 qi1 q4 p q22 q22 r (r - s)) _ q55 :); have q60 : (∀ (q57 : ShelfModel.Sample), Atlas.Rod.sub (q32 (q43.run q57)) (Atlas.Rod.sub (q32
                                                                                                                                       (q43.run q57)) (q44 q57)) = q44 q57) := (fun (q57 : ShelfModel.Sample) => let q58 := (q15.run (q31.run
                                                                        (q43.run q57)) :); (@q0 (q2 q58) (q5 q58) (q7 q58) (q9 q58) (q16 (q31.run (q43.run q57))) (q20 (q31.run (q43.run q57))) (q32 (q43.run q57)) (q44 q57) :) :);
                                                                        have q61 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q56 q45) q60 :); (Transfer.doneBase q43.stage _ q61 :) :); (Transfer.discharge _ _ q34 _ _ q42 q62 :) :);
                                                                        (Transfer.discharge _ _ q34 _ _ q30 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q64 :) :);
                                                                        (Transfer.discharge _ _ q18 _ _ q14 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                        (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q71 :) :);
                                                                        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q73 :)
                                                                      exact Transfer.doneClose _ _ q75); clear p K L M N r s h congr e this; intro capture p capture capture capture capture r s); exact sub_sub_cancel r s] at this, by
     have := h.high.sub (e.to h.target.le); rwa [show r-(r-s)=s by (suffices q0 : ∀ (capture : StationField) {p : Nat.Primes} (capture_1 : ℕ) (capture_2 : ℝ) (capture_3 : (p : Nat.Primes) → Atlas capture p capture_1 capture_2)
                                                                      (capture_4 : Type) {r s : Atlas.Rod (capture_3 p) capture_4 capture_4}, Atlas.Rod.sub r (Atlas.Rod.sub r s) = s from (by
                                                                       set_option backward.isDefEq.respectTransparency false in
                                                                       rename_i qi1 _
                                                                       let q4 := z.toParams
                                                                       let q18 := atlases q4
                                                                       let q19 := maps q4
                                                                       let q22 := q4.L
                                                                       let q34 := rods q4 p q22 q22
                                                                       have q75 := fun (q1 : ShelfModel.Stage) => have q73 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q11 := (Transfer.Prog.models_push _
                                                                         (fun ρ => StationField) (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q71 := (fun (q5 : ShelfModel.Sample → Nat.Primes)
                                                                         (q6 : Rep q1 p q5) => have q69 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q1 q4.n q7) => have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ q4.n _ q7 q11 q8 :); have q67 := (fun (q9 : ShelfModel.Sample → ℝ) (q10 : Rep q1 q4.bar q9) => have q13 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                         (fixed ℝ) _ q4.bar _ q9 q12 q10 :); have q14 := (Transfer.Prog.rep_readType _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q13 :); have q66 := (fun
                                                                         (q15 : Reidx q1) (q16 : (i : ShelfModel.Sample) → (p : Nat.Primes) → Atlas (q2 (q15.run i)) p (q7 (q15.run i)) (q9 (q15.run i))) (q17 : Rep q15.stage q19 q16) =>
                                                                         have q23 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run i)) (@Transfer.Prog.models_empty q15.stage)
                                                                         (@Rep.reidx q1 _ _ _ q2 q3 q15) :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run i)) q23 (Rep.reidx q6 q15) :);
                                                                         have q25 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run i)) q24 (Rep.reidx q8 q15) :); have q26 := (Transfer.Prog.models_push _
                                                                         (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run i)) q25 (@Rep.reidx q1 _ _ _ q9 q10 q15) :); have q27 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ q16 q26 q17 :); have q64 := (fun (q20 : ShelfModel.Sample → Type) (q21 : Rep q15.stage q22 q20) =>
                                                                         have q28 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ q20 q27 q21 :); have q29 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                         (GermKit.U.standard Type) _ q22 _ q20 q28 q21 :); have q30 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q29 :);
                                                                         have q63 := (fun (q31 : Reidx q15.stage) (q32 : (i : ShelfModel.Sample) → Atlas.Rod (q16 (q31.run i) (q5 (q15.run (q31.run i)))) (q20 (q31.run i)) (q20 (q31.run i)))
                                                                         (q33 : Rep q31.stage r q32) => have q35 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q31.run i)))
                                                                         (@Transfer.Prog.models_empty q31.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q31) :); have q36 := (Transfer.Prog.models_push _ (fun ρ =>
                                                                         Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q31.run i))) q35 (Rep.reidx (Rep.reidx q6 q15) q31) :); have q37 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                                         (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q31.run i))) q36 (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q31) :); have q38 := (Transfer.Prog.models_push _ (fun ρ => ℝ)
                                                                         (fixed ℝ) _ q4.bar _ (fun i => q9 (q15.run (q31.run i))) q37 (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q31) :); have q39 := (Transfer.Prog.models_push _
                                                                         (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run i)) q38 (@Rep.reidx _ q18 _ q19 q16 q17 q31) :);
                                                                         have q40 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run i)) q39 (@Rep.reidx _ _ _ _ q20 q21 q31) :);
                                                                         have q41 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run i)) q40 (@Rep.reidx _ _ _ _ q20 q21 q31) :);
                                                                         have q42 := (Transfer.Prog.rep_readType _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) _ _ q41 :); have q62 := (fun (q43 : Reidx q31.stage)
                                                                         (q44 : (i : ShelfModel.Sample) → Atlas.Rod (q16 (q31.run (q43.run i)) (q5 (q15.run (q31.run (q43.run i))))) (q20 (q31.run (q43.run i))) (q20 (q31.run (q43.run i))))
                                                                         (q45 : Rep q43.stage s q44) => have q46 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q4.k _ (fun i => q2 (q15.run (q31.run
                                                                         (q43.run i)))) (@Transfer.Prog.models_empty q43.stage) (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q2 q3 q15) q31) q43) :);
                                                                         have q47 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ (fun i => q5 (q15.run (q31.run (q43.run i)))) q46 (Rep.reidx (Rep.reidx
                                                                         (Rep.reidx q6 q15) q31) q43) :); have q48 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q4.n _ (fun i => q7 (q15.run (q31.run (q43.run i)))) q47
                                                                         (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (Rep.reidx q8 q15) q31) q43) :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ q4.bar _ (fun i => q9
                                                                         (q15.run (q31.run (q43.run i)))) q48 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ _ (@Rep.reidx q1 _ _ _ q9 q10 q15) q31) q43) :);
                                                                         have q50 := (Transfer.Prog.models_push _ (fun ρ => (p : Nat.Primes) → Atlas ρ.1.1.1.2 p ρ.1.2 ρ.2) q18 _ q19 _ (fun i => q16 (q31.run (q43.run i))) q49
                                                                         (@Rep.reidx _ q18 _ q19 _ (@Rep.reidx _ q18 _ q19 q16 q17 q31) q43) :); have q51 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q22 _
                                                                         (fun i => q20 (q31.run (q43.run i))) q50 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q31) q43) :); have q52 := (Transfer.Prog.models_push _ (fun ρ => Type)
                                                                         (GermKit.U.standard Type) _ q22 _ (fun i => q20 (q31.run (q43.run i))) q51 (@Rep.reidx _ _ _ _ _ (@Rep.reidx _ _ _ _ q20 q21 q31) q43) :);
                                                                         have q53 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod (ρ.1.1.2 ρ.1.1.1.1.1.2) ρ.1.2 ρ.2) q34 _ r _ (fun i => q32 (q43.run i)) q52
                                                                         (@Rep.reidx _ q34 _ r q32 q33 q43) :); have q54 := (Transfer.Prog.rep_read _ _ _ _ _ (@Rod.instSub._proof_1 qi1 q4 p q22 q22 r s) _
                                                                         (@Transfer.Prog.models_push _ _ _ q34 _ s _ q44 q53 q45) :); have q55 := (Transfer.Prog.models_push _ (fun ρ => Atlas.Rod
                                                                         (ρ.1.1.1.2 ρ.1.1.1.1.1.1.2) ρ.1.1.2 ρ.1.2) q34 _ (r - s) _ (fun i => Atlas.Rod.sub (q32 (q43.run i)) (q44 i)) q53 q54 :); have q56 := (Transfer.Prog.rep_read _ _ _ _ _
                                                                         (@Rod.instSub._proof_1 qi1 q4 p q22 q22 r (r - s)) _ q55 :); have q60 : (∀ (q57 : ShelfModel.Sample), Atlas.Rod.sub (q32 (q43.run q57)) (Atlas.Rod.sub (q32
                                                                                                                                        (q43.run q57)) (q44 q57)) = q44 q57) := (fun (q57 : ShelfModel.Sample) => let q58 := (q15.run (q31.run
                                                                         (q43.run q57)) :); (@q0 (q2 q58) (q5 q58) (q7 q58) (q9 q58) (q16 (q31.run (q43.run q57))) (q20 (q31.run (q43.run q57))) (q32 (q43.run q57)) (q44 q57) :) :);
                                                                         have q61 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q56 q45) q60 :); (Transfer.doneBase q43.stage _ q61 :) :); (Transfer.discharge _ _ q34 _ _ q42 q62 :) :);
                                                                         (Transfer.discharge _ _ q34 _ _ q30 q63 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q15.stage (Type 1) Type) q64 :) :);
                                                                         (Transfer.discharge _ _ q18 _ _ q14 q66 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q67 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                                         (@Transfer.tr_std q1 Type ℕ) q69 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type Nat.Primes) q71 :) :);
                                                                         (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q73 :)
                                                                       exact Transfer.doneClose _ _ q75); clear p K L M N r s h congr e this; intro capture p capture capture capture capture r s); exact sub_sub_cancel r s] at this⟩

lemma ker : Marks X f.ker (r.pull M) := h.paints.ker h.target

end Plot

end Boat
end OAI.NumberTheory.RankCircuits.Square

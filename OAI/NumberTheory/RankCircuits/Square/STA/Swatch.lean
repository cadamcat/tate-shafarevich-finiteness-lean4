-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Rectangle.Permit

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

/-- Legal assignment of modes at all primes (values at omitted
primes usually immaterial). -/
structure Swatch where
  atP : HPrime → Mode
  legal : Legal atP

namespace Swatch

instance : CoeFun Swatch (fun _ => HPrime → Mode) := ⟨atP⟩

abbrev spaceOf (α : Type*) {S} [Law α S] := S
instance : Law Swatch (spaceOf (HPrime → Mode)) :=
  Law.pull atP
instance : AllLegal Swatch := ⟨fun M => M.legal⟩

theorem legal_atP : Legal atP := legal_fun (fun _ _ h => h)
theorem legal_mk : Legal @mk := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HPrime → Mode), Plot (α := fun i => HPrime → Mode) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn)) x → ∀ (x_1 : ∀ (i : NSA.Obj.El ↑I), (Legal (x i))), Plot (α := fun i => (Legal
    (x i))) (S := trivialSpace Unit) x_1 → Plot (α := fun i => Swatch) (S := spaceOf (HPrime → Mode)) fun i => { atP := x i, legal := x_1 i } from fun I => plot_fun (α := fun i => HPrime → Mode) (β := fun i x => (Legal x) → Swatch)
    fun J r x a => plot_fun (α := fun i => (Legal (x i))) (β := fun i x => Swatch) fun J_1 r x_1 a => h J_1 (fun j => x (ieval r j)) (Plot.reindex (α := fun i => HPrime → Mode) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn))
    (x := x) ‹Plot (α := fun i => HPrime → Mode) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn)) x› r) x_1 ‹Plot (α := fun i => (Legal (x (ieval r i)))) (S := trivialSpace Unit) x_1›
  refine fun I f h g k => (?_ : Plot (α := fun i => Swatch) (S := spaceOf (HPrime → Mode)) fun i => { atP := f i, legal := g i })
  exact h

@[ext] theorem ext (M N : Swatch) (h : ∀ p, M p = N p) : M = N := by
  cases M; cases N
  simp; exact funext h

def const (m : Mode) : Swatch := { atP := fun _ => m, legal := by exact fun I => plot_fun fun J r x a => legal_auto m J }

open Classical in
def twist (M : Swatch) (p : HPrime) (e : ℤˢ) : Swatch :=
  { atP := fun q => if q = p then (M q).twist e else M q, legal := by exact fun I => plot_fun fun J r x a => plot_ite (Plot.app (Plot.app (Plot.app (legal_internal_eq J) (legal_auto hPrimes J) :) a :) (legal_auto p J) :)
                                                                        (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Gauge) × ℤ) (fun ρ => Gauge) (fun ρ => { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) (Transfer.Prog.plot_push
                                                                        ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (legal_atP J)
                                                                        (legal_auto M J) :) a :)) (legal_auto e J))) (Plot.app (Plot.app (legal_atP J) (legal_auto M J) :) a :) }

abbrev canon := const .canon
abbrev sep := const .sep
abbrev ratio := const .ratio

theorem legal_const : Legal const := by unfold const; (set_option backward.isDefEq.respectTransparency false in
                                                                let q6 := internalSpace Dyn
                                                                exact fun (q1 : Probe) => have q26 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Mode) (q5 : Plot q4) => have q12 := (fun (q7 : Probe)
                                                                  (q8 : NSA.Obj.El (Arr q7.obj q2.obj)) (q9 : NSA.Obj.El q7.obj → HPrime) (q10 : Plot q9) => have q11 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :);
                                                                  (Plot.app (Plot.asLegal q5 q7) q11 :) :); have q13 := (@plot_fun q2 (fun i => HPrime) (fun i x => Mode) q6 q6 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x =>
                                                                  instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => q4 i) q12 :); have q24 := (fun (q14 : NSA.Obj.El q2.obj) => fun (q15 : Probe) => have q21 := (fun (q16 : Probe)
                                                                  (q17 : NSA.Obj.El (Arr q16.obj q15.obj)) (q18 : NSA.Obj.El q16.obj → HPrime) (q19 : Plot q18) => @legal_auto _ _ _ (NSA.instAllLegalEl (fixed Gauge)) (q4 q14) q16 :);
                                                                  (@plot_fun q15 (fun i => HPrime) (fun i x => Mode) q6 q6 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x =>
                                                                  q4 q14) q21 :) :); (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (legal_mk q2) q13) q24 (@plot_proof q2 _ q24) :) :);
                                                                  (@plot_fun q1 (fun i => Mode) (fun i x => Swatch) q6 (spaceOf (HPrime → Mode)) (fun i => instLawElInternalSpaceDyn (fixed Gauge)) (fun i x => instLawSpaceOfForallHPrimeMode)
                                                                     (fun i m => { atP := fun x => m, legal := const._proof_1 m }) q26 :))
set_option maxRecDepth 100000 in
theorem legal_twist : Legal twist := by unfold twist; (set_option backward.isDefEq.respectTransparency false in
                                                                let q6 := internalSpace Dyn
                                                                let q7 := spaceOf (HPrime → Mode)
                                                                let q63 := Space.hom q6 q7
                                                                exact fun (q1 : Probe) => have q65 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Swatch) (q5 : Plot q4) => have q62 := (fun (q8 : Probe)
                                                                  (q9 : NSA.Obj.El (Arr q8.obj q2.obj)) (q10 : NSA.Obj.El q8.obj → HPrime) (q11 : Plot q10) => have q60 := (fun (q12 : Probe) (q13 : NSA.Obj.El (Arr q12.obj q8.obj))
                                                                  (q14 : NSA.Obj.El q12.obj → NSA.Obj.El (fixed ℤ)) (q15 : Plot q14) => have q34 := (fun (q16 : Probe) (q17 : NSA.Obj.El (Arr q16.obj q12.obj))
                                                                  (q18 : NSA.Obj.El q16.obj → HPrime) (q19 : Plot q18) => have q20 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) hPrimes q16 :); have q21 := (Plot.app
                                                                  (Plot.app (legal_internal_eq q16) q20) q19 :); have q22 := (Plot.app (@legal_ieval_const q16.obj q12.obj q17 q16) (plot_id q16) :); have q23 := (Plot.app
                                                                  (@legal_ieval_const q12.obj q8.obj q13 q16) q22 :); have q24 := (Plot.app q21 (Plot.app (Plot.asLegal q11 q16) q23) :); have q27 := (fun (q25 : NSA.Obj.El q16.obj) =>
                                                                  Mode.twist._proof_1 ((q4 (ieval q9 (ieval q13 (ieval q17 q25)))).atP (q18 q25)) (q14 (ieval q17 q25)) :); have q28 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                  (Option Unit))) Transfer.Prog.empty q16 :); have q29 := (Plot.app (@legal_ieval_const q8.obj q2.obj q9 q16) q23 :); have q30 := (Plot.app (legal_atP q16) (Plot.app
                                                                  (Plot.asLegal q5 q16) q29) :); have q31 := (Transfer.Prog.plot_push _ (fun ρ => Gauge) q28 (Plot.app q30 q19) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => ℤ) q31
                                                                  (Plot.app (Plot.asLegal q15 q16) q22) :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q18 i = q10 (ieval q13 (ieval q17 i)))) (fun i => Mode.twist ((q4 (ieval q9
                                                                  (ieval q13 (ieval q17 i)))).atP (q18 i)) (q14 (ieval q17 i))) _ q24 (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q32) (Plot.app q30 q19) :) :); have q35 := (@plot_fun q12
                                                                  (fun i => HPrime) (fun i x => Mode) q6 q6 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawElInternalSpaceDyn (fixed Gauge)) (fun (i : NSA.Obj.El q12.obj) =>
                                                                  fun (q : HPrime) => @ite Mode (q = q10 (ieval q13 i)) (Classical.propDecidable (q = q10 (ieval q13 i))) (Mode.twist ((q4 (ieval q9 (ieval q13 i))).atP q) (q14 i)) ((q4
                                                                  (ieval q9 (ieval q13 i))).atP q)) q34 :); have q58 : (∀ (q36 : NSA.Obj.El q12.obj), ∀ (q37 : Probe), @Plot q37 (fun i => HPrime → Mode) (Space.hom q6 q6) _ (fun
                                                                                                              (i : NSA.Obj.El q37.obj) => fun (q : HPrime) => @ite Mode (q = q10 (ieval q13 q36)) (Classical.propDecidable (q = q10
                                                                                                              (ieval q13 q36))) (Mode.twist ((q4 (ieval q9 (ieval q13 q36))).atP q) (q14 q36)) ((q4 (ieval q9 (ieval q13 q36))).atP q))) := (fun
                                                                  (q36 : NSA.Obj.El q12.obj) => let q46 := (q4 (ieval q9 (ieval q13 q36)) :); (fun (q37 : Probe) => have q55 := (fun (q38 : Probe) (q39 : NSA.Obj.El (Arr q38.obj q37.obj))
                                                                  (q40 : NSA.Obj.El q38.obj → HPrime) (q41 : Plot q40) => have q42 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) hPrimes q38 :); have q43 := (Plot.app
                                                                  (Plot.app (legal_internal_eq q38) q42) q41 :); have q44 := (@legal_auto _ _ _ (NSA.instAllLegalEl hPrimes) (q10 (ieval q13 q36)) q38 :); have q48 := (fun
                                                                  (q45 : NSA.Obj.El q38.obj) => Mode.twist._proof_1 (q46.atP (q40 q45)) (q14 q36) :); have q49 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed
                                                                  (Option Unit))) Transfer.Prog.empty q38 :); have q50 := (Plot.app (legal_atP q38) (@legal_auto _ _ _ instAllLegal q46 q38) :); have q51 := (Transfer.Prog.plot_push _
                                                                  (fun ρ => Gauge) q49 (Plot.app q50 q41) :); have q52 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℤ)) (q14 q36) q38 :);
                                                                  have q53 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 (Transfer.Prog.plot_push _ (fun ρ => ℤ) q51 q52) :); (@plot_ite _ _ _ _ _ (fun i => Classical.propDecidable (q40 i = q10
                                                                  (ieval q13 q36))) (fun i => Mode.twist (q46.atP (q40 i)) (q14 q36)) _ (Plot.app q43 q44) q53 (Plot.app q50 q41) :) :); (@plot_fun q37 (fun i => HPrime) (fun i x =>
                                                                  Mode) q6 q6 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawElInternalSpaceDyn (fixed Gauge)) (fun (i : NSA.Obj.El q37.obj) => fun (q : HPrime) => @ite Mode
                                                                  (q = q10 (ieval q13 q36)) (Classical.propDecidable (q = q10 (ieval q13 q36))) (Mode.twist (q46.atP q) (q14 q36)) (q46.atP q)) q55 :) :) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                  (Plot.app (legal_mk q12) q35) q58 (@plot_proof q12 _ q58) :) :); (@plot_fun q8 (fun i => NSA.Obj.El (fixed ℤ)) (fun i x => Swatch) q6 q7 (fun i => instLawElInternalSpaceDyn
                                                                  (fixed ℤ)) (fun i x => instLawSpaceOfForallHPrimeMode) (fun (i : NSA.Obj.El q8.obj) => fun (e : NSA.Obj.El (fixed ℤ)) => @mk (fun (q : HPrime) => @ite Mode (q = q10 i)
                                                                  (Classical.propDecidable (q = q10 i)) (Mode.twist ((q4 (ieval q9 i)).atP q) e) ((q4 (ieval q9 i)).atP q)) (twist._proof_1 (q4 (ieval q9 i)) (q10 i) e)) q60 :) :);
                                                                  (@plot_fun q2 (fun i => HPrime) (fun i x => NSA.Obj.El (fixed ℤ) → Swatch) q6 q63 (fun i => instLawElInternalSpaceDyn hPrimes) (fun i x => instLawForallHom) (fun
                                                                  (i : NSA.Obj.El q2.obj) => fun (p : HPrime) => fun (e : NSA.Obj.El (fixed ℤ)) => @mk (fun (q : HPrime) => @ite Mode (q = p) (Classical.propDecidable (q = p)) (Mode.twist
                                                                  ((q4 i).atP q) e) ((q4 i).atP q)) (twist._proof_1 (q4 i) p e)) q62 :) :);
                                                                  (@plot_fun q1 (fun i => Swatch) (fun i x => HPrime → NSA.Obj.El (fixed ℤ) → Swatch) q7 (Space.hom q6 q63) (fun i => instLawSpaceOfForallHPrimeMode) (fun i x =>
                                                                     instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun (M : Swatch) => fun (p : HPrime) => fun (e : NSA.Obj.El (fixed ℤ)) => @mk (fun (q : HPrime) => @ite Mode (q = p)
                                                                     (Classical.propDecidable (q = p)) (Mode.twist (M.atP q) e) (M.atP q)) (twist._proof_1 M p e)) q65 :))

@[simp] theorem const_at (m : Mode) (p : HPrime) : const m p = m := rfl
@[simp] theorem canon_at (p : HPrime) : canon p = .canon := rfl
@[simp] theorem sep_at (p : HPrime) : sep p = .sep := rfl
@[simp] theorem ratio_at (p : HPrime) : ratio p = .ratio := rfl

variable (M : Swatch)

open Classical in
theorem twist_at (p e q) :
    M.twist p e q = if q = p then (M q).twist e else M q := rfl

@[simp] theorem twist_at_self (p e) : M.twist p e p = (M p).twist e := by simp [twist_at]
theorem twist_at_ne {p q} (h : q ≠ p) (e) : M.twist p e q = M q := by simp [twist_at,h]

@[simp] theorem twist_zero (p) : M.twist p 0 = M := by ext; simp [twist_at]
theorem twist_add (p e f) : M.twist p (e+f) = (M.twist p e).twist p f := by
  ext q; simp only [twist_at]; split
  · exact Mode.twist_add ..
  · rfl

end Swatch

namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- Valid at all retained primes. -/
def Worn (z : Station) (M : Swatch) : Prop := ∀ p, z.Has p → z.Valid (M p)

variable {z : Station} {M N : Swatch}

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Valid.worn {m} (h : z.Valid m) : z.Worn (.const m) := fun _ _ => h

theorem worn_canon (z : Station) : z.Worn .canon := z.valid_canon.worn
theorem worn_sep (z : Station) : z.Worn .sep := z.valid_sep.worn
theorem worn_ratio (z : Station) : z.Worn .ratio := z.valid_ratio.worn

theorem Worn.twist (h : z.Worn M) (p : HPrime) {e} (he : z.d.Mod (z.load e)) :
    z.Worn (M.twist p e) := by
  intro q hq; rw [Swatch.twist_at]; split
  · exact (h q hq).twist he
  · exact h q hq


/-- Global subordination (not including validity). -/
def Under (z : Station) (s : Slot) (M N : Swatch) : Prop :=
  ∀ p, z.Has p → z.Sub s p (M p) (N p)

variable {s : Slot}

theorem under_refl (z : Station) (s : Slot) (M : Swatch) : z.Under s M M :=
  fun _ _ => z.sub_refl ..

theorem Under.trans (h : z.Under s M N) {O} (k : z.Under s N O) :
    z.Under s M O := fun p hp => (h p hp).trans (k p hp)

theorem Under.twist (h : z.Under s M N) (p e) :
    z.Under s (M.twist p e) (N.twist p e) := by
  intro q hq; rw [Swatch.twist_at,Swatch.twist_at]; split
  · exact (h q hq).twist e
  · exact h q hq

theorem under_sep (z : Station) (s : Slot) : z.Under s .canon .sep :=
  fun _ _ => z.sub_shape Mode.sep.shape_min (by simp) _ _

theorem under_ratio (z : Station) (s : Slot) : z.Under s .sep .ratio :=
  fun _ _ => z.sub_shape Mode.sep.shape_max (by simp) _ _

theorem common_upper (s : Slot) (hm : z.Worn M) (hn : z.Worn N) :
    ∃ O, z.Worn O ∧ z.Under s M O ∧ z.Under s N O := by
  refine ⟨{ atP := fun p => Mode.ratio.twist (min (M p).shift (N p).shift), legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Gauge) × ℤ) (fun ρ => Gauge) (fun ρ =>
                                                                                          { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty Mode.ratio) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fun ρ => ρ.2.shift)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J) :) a :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fun ρ =>
    ρ.2.shift) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J) :) a :)))))) }, ?_, ?_, ?_⟩
  · intro p hp
    apply z.valid_ratio.twist
    rcases min_choice (M p).shift (N p).shift with e|e
    · rw [e]; exact hm p hp
    · rw [e]; exact hn p hp
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_max _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_max _) (by simp) _ _

theorem common_lower (s : Slot) (hm : z.Worn M) (hn : z.Worn N) :
    ∃ O, z.Worn O ∧ z.Under s O M ∧ z.Under s O N := by
  refine ⟨{ atP := fun p => Mode.canon.twist (max (M p).shift (N p).shift), legal := by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × Gauge) × ℤ) (fun ρ => Gauge) (fun ρ =>
                                                                                          { shape := ρ.1.2.shape, shift := ρ.1.2.shift + ρ.2 }) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (legal_auto
    (Transfer.Prog.push PUnit.{1} (fun ρ => Gauge) (fixed Gauge) Transfer.Prog.empty Mode.canon) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℤ) × ℤ) (fun ρ => ℤ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push
    ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fun ρ => ρ.2.shift)
    (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto M J) :) a :)))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Gauge) (fun ρ => ℤ) (fun ρ =>
    ρ.2.shift) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Gauge) (legal_auto Transfer.Prog.empty J) (Plot.app (Plot.app (Swatch.legal_atP J) (legal_auto N J) :) a :)))))) }, ?_, ?_, ?_⟩
  · intro p hp
    apply z.valid_canon.twist
    rcases max_choice (M p).shift (N p).shift with e|e
    · rw [e]; exact hm p hp
    · rw [e]; exact hn p hp
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_min _) (by simp) _ _
  · intro p _
    exact z.sub_shape (by simp; exact Mode.shape_min _) (by simp) _ _

end Station
end OAI.NumberTheory.RankCircuits.Square

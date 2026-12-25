-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: stamp parameters and HX wire signature. -/
module

public import OAI.NumberTheory.RankCircuits.Rectangle.Guards
public import OAI.NumberTheory.RankCircuits.Rectangle.SlotOrder
public import OAI.NumberTheory.RankCircuits.Lens.Sized

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open Square HX NSA Growth

set_option synthInstance.maxSize 4096

variable {z : Params} {kx : HX.Sig z.G}

variable {s t u : Slot} {x y : ℝˢ}

/-- Interior cut. -/
def Notch (s : Slot) (x : ℝˢ) := s.a < x ∧ x < s.b

namespace Wise
abbrev fore (s : Slot) (x : ℝˢ) := s.trim s.a x
abbrev aft (s : Slot) (x : ℝˢ) := s.trim x s.b
lemma fore_le (s : Slot) (x : ℝˢ) : fore s x ≤ s := s.trim_le ..
lemma aft_le (s : Slot) (x : ℝˢ) : aft s x ≤ s := s.trim_le ..
end Wise

namespace Notch
open Wise

lemma before (h : Notch s x) : s.Cell s.a x := ⟨le_rfl,h.1.le,h.2.le⟩
lemma after (h : Notch s x) : s.Cell x s.b := ⟨h.1.le,h.2.le,le_rfl⟩
lemma seam (h : Notch s x) : (fore s x).b = x ∧ (aft s x).a = x :=
  ⟨(h.before.trim h.1).2, (h.after.trim h.2).1⟩
lemma apart (h : Notch s x) : (fore s x).Apart (aft s x) :=
  Or.inl (h.seam.1.trans h.seam.2.symm).le
lemma sum (h : Notch s x) : s.mu = (fore s x).mu + (aft s x).mu := by
  rw [fore,aft,h.before.trim_mu h.1,h.after.trim_mu h.2,s.muOn_add,s.muOn_full]

lemma le_fore (h : Notch s x) (ht : t ≤ s) (p : t.b ≤ x) : t ≤ fore s x := by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [fore,s.trim_t]
  exact ⟨⟨(h.before.trim h.1).1.le.trans ht.1.1,p.trans h.seam.1.ge⟩,ht.2⟩
lemma le_aft (h : Notch s x) (ht : t ≤ s) (p : x ≤ t.a) : t ≤ aft s x := by
  rw [Slot.le_def,HB.subset] at ht ⊢
  rw [aft,s.trim_t]
  exact ⟨⟨h.seam.2.le.trans p, ht.1.2.trans (h.after.trim h.2).2.ge⟩,ht.2⟩
end Notch

open Wise in
structure Wise (z : Params) {kx : HX.Sig z.G} {C : HX z.G kx} {X : Slot → C.Obj}
    (r : ∀ s t, X s ⟶ₕ X t) : Prop where
  legal_X : Legal X
  legal_r : Legal r
  self {s : Slot} : z.Live s → r s s = Hom.id _
  trans {s t u : Slot} : z.Live s → t ≤ s → u ≤ t → (r t u).comp (r s t) = r s u
  split {s : Slot} {x : ℝˢ} : z.Live s → Notch s x →
    ((r s (fore s x)).pair (r s (aft s x))).Bijective

namespace Wise

variable {C : HX z.G kx} {X Y : Slot → C.Obj}
  {r : ∀ s t, X s ⟶ₕ X t} (w : Wise z r) {o : Obs z.G}

include w

open Classical in
def dial (w : Wise z r) (s : Slot) : RadialView (X s) := fun x =>
  if h : z.Live s ∧ Notch s x then
    (Hom.inv _ (w.split h.1 h.2)).comp ((r s (fore s x)).pair 0)
  else if s.b ≤ x then Hom.id _ else 0

omit w in
set_option maxRecDepth 100000 in
lemma legal_dial (z : Params) {kx : HX.Sig z.G} (C : HX z.G kx) : Legal (@dial z kx C) := by
  unfold dial; (set_option backward.isDefEq.respectTransparency false in
                let q5 := z.G
                let q7 := internalSpace Dyn
                let q8 := C.zoneSpace
                let q13 := Space.hom q7 (Space.hom q7 q8)
                let q25 := fixed ℝ
                let q33 := fun (ρ : PUnit.{1}) => Stamp
                let q38 := fun (ρ : (_ : (_ : PUnit.{1}) × ℝ) × ℝ) => ρ.1.2 ≤ ρ.2
                have q119 := fun {q113 : Slot → HX.Obj C} {q114 : (s t : Slot) → Hom (q113 s) (q113 t)} (q115 : Wise z q114) (q116 : Slot) (q117 : NSA.Obj.El q25) (q118 : Params.Live z q116 ∧ Notch q116 q117) => split q115 (And.left q118)
                  (And.right q118)
                let q154 := Space.hom (trivialSpace Unit) q13
                exact fun (q1 : Probe) => have q156 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Slot → HX.Obj C) (q6 : Plot q4) => have q153 := (fun (q9 : Probe) (q10 : NSA.Obj.El
                  (Arr q9.obj q2.obj)) (q11 : (j : NSA.Obj.El q9.obj) → (s t : Slot) → Hom (q4 (ieval q10 j) s) (q4 (ieval q10 j) t)) (q12 : Plot q11) => have q151 := (fun (q14 : Probe) (q15 : NSA.Obj.El (Arr q14.obj q9.obj))
                  (q16 : ∀ (j : NSA.Obj.El q14.obj), Wise z (q11 (ieval q15 j))) (q17 : Plot q16) => have q149 := (fun (q18 : Probe) (q19 : NSA.Obj.El (Arr q18.obj q14.obj)) (q20 : NSA.Obj.El q18.obj → Slot) (q21 : Plot q20) =>
                  have q147 := (fun (q22 : Probe) (q23 : NSA.Obj.El (Arr q22.obj q18.obj)) (q24 : NSA.Obj.El q22.obj → NSA.Obj.El q25) (q26 : Plot q24) => have q27 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                  (Option Unit))) Transfer.Prog.empty q22 :); have q29 := (fun (q28 : NSA.Obj.El q22.obj) => HB.b._proof_1 (Slot.I (q20 (ieval q23 q28))) :); have q31 := (fun (q30 : NSA.Obj.El q22.obj) => Slot.I._proof_1 (q20
                  (ieval q23 q30)) :); have q32 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q22) (plot_id q22) :); have q34 := (Transfer.Prog.plot_push _ q33 q27 (Plot.app (Plot.asLegal q21 q22) q32) :);
                  have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q20 (ieval q23 i))) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q34) :); have q36 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                  (fun i => Slot.b (q20 (ieval q23 i))) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q35) :); have q37 := (@legal_auto _ _ _ (instAllLegalEl q25) (Params.slotCap z) q22 :); have q39 := (Transfer.Prog.plot_readProp _ q38
                  (Transfer.Prog.plot_push _ (fun ρ => ℝ) q36 q37) :); have q42 := (fun (q40 : NSA.Obj.El q22.obj) => @instInvHy._proof_1 ℝ Real.instInv (Slot.a (q20 (ieval q23 q40))) :); have q44 := (fun (q43 : NSA.Obj.El q22.obj) =>
                  HB.a._proof_1 (Slot.I (q20 (ieval q23 q43))) :); have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.a (q20 (ieval q23 i))) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q44 q35) :);
                  have q46 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 (@Transfer.Prog.plot_read _ _ _ _ _ _ q42 q45) :); have q47 := (Transfer.Prog.plot_readProp _ q38 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q46 q37) :);
                  have q49 := (fun (q48 : NSA.Obj.El q22.obj) => Slot.t._proof_1 (q20 (ieval q23 q48)) :); have q50 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.t (q20 (ieval q23 i))) q27
                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q34) :); have q51 := (Transfer.Prog.plot_readProp _ q38 (Transfer.Prog.plot_push _ (fun ρ => ℝ) q50 q37) :); have q52 := (Plot.app (Plot.app (legal_and q22) q39) (Plot.app
                  (Plot.app (legal_and q22) q47) q51) :); have q53 := (@Plot.app _ _ _ _ _ _ _ _ (legal_and q22) (fun i => Params.Live z (q20 (ieval q23 i))) q52 :); have q54 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2)
                  (Transfer.Prog.plot_push _ (fun ρ => ℝ) q45 q26) :); have q55 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q20 (ieval q23 i))) (Transfer.Prog.plot_push _ (fun ρ => ℝ) q27 q26)
                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q29 q35) :); have q56 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q55 :); have q57 := (@Plot.app _ _ _ _ _ _ _ _ q53 (fun i => Notch (q20 (ieval q23 i)) (q24 i)) (Plot.app
                  (Plot.app (legal_and q22) q54) q56) :); have q111 := (fun (q106 : Probe) (q107 : NSA.Obj.El (Arr q106.obj q22.obj)) (q108 : ∀ (j : NSA.Obj.El q106.obj), Params.Live z (q20 (ieval q23 (ieval q107 j))) ∧ Notch (q20
                  (ieval q23 (ieval q107 j))) (q24 (ieval q107 j))) (q109 : NSA.Obj.El q106.obj) => split (q16 (ieval q19 (ieval q23 (ieval q107 q109)))) (And.left (q108 q109)) (@And.right _ _ (q108 q109)) :);
                  have q112 : (∀ (q58 : Probe) (q59 : NSA.Obj.El (Arr q58.obj q22.obj)) (q60 : ∀ (j : NSA.Obj.El q58.obj), Params.Live z (q20 (ieval q23 (ieval q59 j))) ∧ Notch (q20 (ieval q23 (ieval q59 j))) (q24
                    (ieval q59 j))), Plot q60 → Plot fun i => Hom.comp (Hom.inv (Hom.pair (q11 (ieval q15 (ieval q19 (ieval q23 (ieval q59 i)))) (q20 (ieval q23 (ieval q59 i))) ((fun i => fore (q20 (ieval q23 (ieval q59 i))) (q24
                    (ieval q59 i))) i)) (q11 (ieval q15 (ieval q19 (ieval q23 (ieval q59 i)))) (q20 (ieval q23 (ieval q59 i))) (aft (q20 (ieval q23 (ieval q59 i))) (q24 (ieval q59 i))))) ((fun i => q111 q58 q59 q60 i) i)) (Hom.pair (q11
                    (ieval q15 (ieval q19 (ieval q23 (ieval q59 i)))) (q20 (ieval q23 (ieval q59 i))) ((fun i => fore (q20 (ieval q23 (ieval q59 i))) (q24 (ieval q59 i))) i)) 0)) := (fun (q58 : Probe) (q59 : NSA.Obj.El
                  (Arr q58.obj q22.obj)) (q60 : ∀ (j : NSA.Obj.El q58.obj), Params.Live z (q20 (ieval q23 (ieval q59 j))) ∧ Notch (q20 (ieval q23 (ieval q59 j))) (q24 (ieval q59 j))) (q61 : Plot q60) => have q62 := (Plot.app
                  (@legal_ieval_const q58.obj q22.obj q59 q58) (plot_id q58) :); have q63 := (Plot.app (@legal_ieval_const q22.obj q18.obj q23 q58) q62 :); have q64 := (Plot.app (@legal_ieval_const q18.obj q14.obj q19 q58) q63 :);
                  have q65 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q58) q64 :); have q66 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q58) q65 :); have q67 := (Plot.app (Plot.app (Plot.asLegal q6 q58) q66) (Plot.app
                  (Plot.asLegal q21 q58) q63) :); have q70 := (fun (q68 : NSA.Obj.El q58.obj) => Slot.trim._proof_5 (q20 (ieval q23 (ieval q59 q68))) (Slot.a (q20 (ieval q23 (ieval q59 q68)))) (q24 (ieval q59 q68)) :);
                  have q71 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q58 :); have q72 := (Transfer.Prog.plot_push _ q33 q71 (Plot.app (Plot.asLegal q21 q58) q63) :); have q75 := (fun
                  (q73 : NSA.Obj.El q58.obj) => HB.a._proof_1 (Slot.I (q20 (ieval q23 (ieval q59 q73)))) :); have q78 := (fun (q76 : NSA.Obj.El q58.obj) => Slot.I._proof_1 (q20 (ieval q23 (ieval q59 q76))) :);
                  have q79 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i => Slot.I (q20 (ieval q23 (ieval q59 i)))) q71 (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q72) :); have q80 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                  ℝ) _ _ (fun i => Slot.a (q20 (ieval q23 (ieval q59 i)))) q72 (@Transfer.Prog.plot_read _ _ _ _ _ _ q75 q79) :); have q81 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q80 (Plot.app (Plot.asLegal q26 q58) q62) :);
                  let q82 := (fun i => fore (q20 (ieval q23 (ieval q59 i))) (q24 (ieval q59 i)) :); have q83 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q6 q58) q66) q82 (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q81) :);
                  have q86 := (fun (q84 : NSA.Obj.El q58.obj) => Slot.trim._proof_5 (q20 (ieval q23 (ieval q59 q84))) (q24 (ieval q59 q84)) (Slot.b (q20 (ieval q23 (ieval q59 q84)))) :); have q89 := (fun (q87 : NSA.Obj.El q58.obj) =>
                  HB.b._proof_1 (Slot.I (q20 (ieval q23 (ieval q59 q87)))) :); have q90 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q72 (Plot.app (Plot.asLegal q26 q58) q62) :); have q91 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _
                  (fun i => Slot.b (q20 (ieval q23 (ieval q59 i)))) q90 (@Transfer.Prog.plot_read _ _ _ _ _ _ q89 q79) :); have q92 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (Plot.asLegal q6 q58) q66) (fun i => aft (q20 (ieval q23
                  (ieval q59 i))) (q24 (ieval q59 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q91) :); have q93 := (Plot.app (Plot.app (@Obj.legal_prod q5 kx C q58) q83) q92 :); have q94 := (Plot.app (Plot.app
                  (@Hom.legal_comp q5 kx C q58) q67) q93 :); have q95 := (Plot.app (Plot.app (@Hom.legal_inv q5 kx C q58) q67) q93 :); have q96 := (Plot.app (Plot.app (@Hom.legal_pair q5 kx C q58) q67) q83 :); have q97 := (Plot.app
                  (Plot.app (Plot.asLegal q12 q58) q65) (Plot.app (Plot.asLegal q21 q58) q63) :); have q98 := (@Plot.app _ _ _ _ _ _ _ _ q97 q82 (@Transfer.Prog.plot_read _ _ _ _ _ _ q70 q81) :); have q99 := (Plot.app (Plot.app
                  (Plot.app q96 q92) q98) (@Plot.app q58 _ _ q7 q8 _ _ _ q97 _ (@Transfer.Prog.plot_read _ _ _ _ _ _ q86 q91)) :); have q102 := (fun (q100 : NSA.Obj.El q58.obj) => split (q16 (ieval q19 (ieval q23 (ieval q59 q100))))
                  (And.left (q60 q100)) (@And.right _ _ (q60 q100)) :); have q103 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q95 q99) q102 (@plot_proof q58 _ q102) :); have q104 := (Plot.app (Plot.app (@Hom.legal_zero q5 kx C q58) q67) q92 :);
                  (Plot.app (Plot.app (Plot.app q94 q67) q103) (Plot.app (Plot.app (Plot.app q96 q92) q98) q104) :) :); have q120 := (@plot_fun q22 (fun i => Params.Live z (q20 (ieval q23 i)) ∧ Notch (q20 (ieval q23 i)) (q24 i)) (fun i x =>
                  Hom (q4 (ieval q10 (ieval q15 (ieval q19 (ieval q23 i)))) (q20 (ieval q23 i))) (q4 (ieval q10 (ieval q15 (ieval q19 (ieval q23 i)))) (q20 (ieval q23 i)))) (trivialSpace Unit) q8 (fun i => instLawTrivialSpaceUnit
                  (Params.Live z (q20 (ieval q23 i)) ∧ Notch (q20 (ieval q23 i)) (q24 i))) (fun i x => Hom.instLawZoneSpace) (fun i h => Hom.comp (Hom.inv (Hom.pair (q11 (ieval q15 (ieval q19 (ieval q23 i))) (q20 (ieval q23 i)) (fore (q20
                  (ieval q23 i)) (q24 i))) (q11 (ieval q15 (ieval q19 (ieval q23 i))) (q20 (ieval q23 i)) (aft (q20 (ieval q23 i)) (q24 i)))) (q119 (q16 (ieval q19 (ieval q23 i))) (q20 (ieval q23 i)) (q24 i) h)) (Hom.pair (q11 (ieval q15
                  (ieval q19 (ieval q23 i))) (q20 (ieval q23 i)) (fore (q20 (ieval q23 i)) (q24 i))) 0)) q112 :); have q144 := (fun (q121 : Probe) (q122 : NSA.Obj.El (Arr q121.obj q22.obj))
                  (q123 : ∀ (j : NSA.Obj.El q121.obj), ¬(Params.Live z (q20 (ieval q23 (ieval q122 j))) ∧ Notch (q20 (ieval q23 (ieval q122 j))) (q24 (ieval q122 j)))) (q124 : Plot q123) => have q125 := (@legal_auto _ _ _ (instAllLegalEl
                  (fixed (Option Unit))) Transfer.Prog.empty q121 :); have q128 := (fun (q126 : NSA.Obj.El q121.obj) => HB.b._proof_1 (Slot.I (q20 (ieval q23 (ieval q122 q126)))) :); have q131 := (fun (q129 : NSA.Obj.El q121.obj) =>
                  Slot.I._proof_1 (q20 (ieval q23 (ieval q122 q129))) :); have q132 := (Plot.app (@legal_ieval_const q121.obj q22.obj q122 q121) (plot_id q121) :); have q133 := (Plot.app
                  (@legal_ieval_const q22.obj q18.obj q23 q121) q132 :); have q134 := (Transfer.Prog.plot_push _ q33 q125 (Plot.app (Plot.asLegal q21 q121) q133) :); have q135 := (@Transfer.Prog.plot_push _ _ (fun ρ => Band) _ _ (fun i =>
                  Slot.I (q20 (ieval q23 (ieval q122 i)))) q125 (@Transfer.Prog.plot_read _ _ _ _ _ _ q131 q134) :); have q136 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i => Slot.b (q20 (ieval q23 (ieval q122 i)))) q125
                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q128 q135) :); have q137 := (Transfer.Prog.plot_push _ (fun ρ => ℝ) q136 (Plot.app (Plot.asLegal q26 q121) q132) :); have q138 := (Plot.app
                  (@legal_ieval_const q18.obj q14.obj q19 q121) q133 :); have q139 := (Plot.app (@legal_ieval_const q14.obj q9.obj q15 q121) q138 :); have q140 := (Plot.app (@legal_ieval_const q9.obj q2.obj q10 q121) q139 :);
                  have q141 := (Plot.app (Plot.app (Plot.asLegal q6 q121) q140) (Plot.app (Plot.asLegal q21 q121) q133) :); have q142 := (Plot.app (Plot.app (@Hom.legal_zero q5 kx C q121) q141) q141 :); (@plot_ite _ _ _ _ _ (fun i =>
                  LinearOrder.toDecidableLE (Slot.b (q20 (ieval q23 (ieval q122 i)))) (q24 (ieval q122 i))) _ _ (Transfer.Prog.plot_readProp _ q38 q137) (Plot.app (@Hom.legal_id q5 kx C q121) q141) q142 :) :); have q145 := (@plot_fun q22
                  (fun i => ¬(Params.Live z (q20 (ieval q23 i)) ∧ Notch (q20 (ieval q23 i)) (q24 i))) (fun i x => Hom (q4 (ieval q10 (ieval q15 (ieval q19 (ieval q23 i)))) (q20 (ieval q23 i))) (q4 (ieval q10 (ieval q15 (ieval q19
                  (ieval q23 i)))) (q20 (ieval q23 i)))) (trivialSpace Unit) q8 (fun i => instLawTrivialSpaceUnit ¬(Params.Live z (q20 (ieval q23 i)) ∧ Notch (q20 (ieval q23 i)) (q24 i))) (fun i x => Hom.instLawZoneSpace) (fun i h =>
                  if Slot.b (q20 (ieval q23 i)) ≤ q24 i then Hom.id (q4 (ieval q10 (ieval q15 (ieval q19 (ieval q23 i)))) (q20 (ieval q23 i))) else 0) q144 :); (@plot_dite _ _ _ _ _ (fun (i : NSA.Obj.El q22.obj) => @instDecidableAnd
                  (Params.Live z (q20 (ieval q23 i))) (Notch (q20 (ieval q23 i)) (q24 i)) (Classical.propDecidable (Params.Live z (q20 (ieval q23 i)))) (Classical.propDecidable (Notch (q20 (ieval q23 i)) (q24 i)))) _ _ q57 q120 q145 :) :);
                  (@plot_fun q18 (fun i => NSA.Obj.El q25) (fun i x => Hom (q4 (ieval q10 (ieval q15 (ieval q19 i))) (q20 i)) (q4 (ieval q10 (ieval q15 (ieval q19 i))) (q20 i))) q7 q8 (fun i => instLawElInternalSpaceDyn q25) (fun i x =>
                  Hom.instLawZoneSpace) (fun (i : NSA.Obj.El q18.obj) => fun (x : NSA.Obj.El q25) => @dite (Hom (q4 (ieval q10 (ieval q15 (ieval q19 i))) (q20 i)) (q4 (ieval q10 (ieval q15 (ieval q19 i))) (q20 i))) (Params.Live z
                  (q20 i) ∧ Notch (q20 i) x) (@instDecidableAnd (Params.Live z (q20 i)) (Notch (q20 i) x) (Classical.propDecidable (Params.Live z (q20 i))) (Classical.propDecidable (Notch (q20 i) x))) (fun h => Hom.comp (Hom.inv (Hom.pair
                  (q11 (ieval q15 (ieval q19 i)) (q20 i) (fore (q20 i) x)) (q11 (ieval q15 (ieval q19 i)) (q20 i) (aft (q20 i) x))) (q119 (q16 (ieval q19 i)) (q20 i) x h)) (Hom.pair (q11 (ieval q15 (ieval q19 i)) (q20 i) (fore
                  (q20 i) x)) 0)) (fun h => if Slot.b (q20 i) ≤ x then Hom.id (q4 (ieval q10 (ieval q15 (ieval q19 i))) (q20 i)) else 0)) q147 :) :); (@plot_fun q14 (fun i => Slot) (fun i x => NSA.Obj.El q25 → Hom (q4 (ieval q10
                  (ieval q15 i)) x) (q4 (ieval q10 (ieval q15 i)) x)) q7 (Space.hom q7 q8) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q14.obj) => fun (s : Slot) => fun
                  (x : NSA.Obj.El q25) => @dite (Hom (q4 (ieval q10 (ieval q15 i)) s) (q4 (ieval q10 (ieval q15 i)) s)) (Params.Live z s ∧ Notch s x) (@instDecidableAnd (Params.Live z s) (Notch s x) (Classical.propDecidable
                  (Params.Live z s)) (Classical.propDecidable (Notch s x))) (fun h => Hom.comp (Hom.inv (Hom.pair (q11 (ieval q15 i) s (fore s x)) (q11 (ieval q15 i) s (aft s x))) (q119 (q16 i) s x h)) (Hom.pair (q11 (ieval q15 i) s
                  (fore s x)) 0)) (fun h => if Slot.b s ≤ x then Hom.id (q4 (ieval q10 (ieval q15 i)) s) else 0)) q149 :) :); (@plot_fun q9 (fun i => Wise z (q11 i)) (fun i x => (s : Slot) → NSA.Obj.El q25 → Hom (q4 (ieval q10 i) s) (q4
                  (ieval q10 i) s)) (trivialSpace Unit) q13 (fun i => instLawTrivialSpaceUnit (Wise z (q11 i))) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q9.obj) => fun (w : Wise z (q11 i)) => fun (s : Slot) => fun
                  (x : NSA.Obj.El q25) => @dite (Hom (q4 (ieval q10 i) s) (q4 (ieval q10 i) s)) (Params.Live z s ∧ Notch s x) (@instDecidableAnd (Params.Live z s) (Notch s x) (Classical.propDecidable (Params.Live z s))
                  (Classical.propDecidable (Notch s x))) (fun h => Hom.comp (Hom.inv (Hom.pair (q11 i s (fore s x)) (q11 i s (aft s x))) (q119 w s x h)) (Hom.pair (q11 i s (fore s x)) 0)) (fun h => if Slot.b s ≤ x then Hom.id (q4
                  (ieval q10 i) s) else 0)) q151 :) :); (@plot_fun q2 (fun i => (s t : Slot) → Hom (q4 i s) (q4 i t)) (fun i x => Wise z x → (s : Slot) → NSA.Obj.El q25 → Hom (q4 i s) (q4 i s)) q13 q154 (fun i => instLawForallHom)
                  (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q2.obj) => fun {r : (s t : Slot) → Hom (q4 i s) (q4 i t)} => fun (w : Wise z r) => fun (s : Slot) => fun (x : NSA.Obj.El q25) => @dite (Hom (q4 i s) (q4 i s))
                  (Params.Live z s ∧ Notch s x) (@instDecidableAnd (Params.Live z s) (Notch s x) (Classical.propDecidable (Params.Live z s)) (Classical.propDecidable (Notch s x))) (fun h => Hom.comp (Hom.inv (Hom.pair (r s (fore s x)) (r s
                  (aft s x))) (q119 w s x h)) (Hom.pair (r s (fore s x)) 0)) (fun h => if Slot.b s ≤ x then Hom.id (q4 i s) else 0)) q153 :) :);
                  (@plot_fun q1 (fun i => Slot → HX.Obj C) (fun i x => {r : (s t : Slot) → Hom (x s) (x t)} → Wise z r → (s : Slot) → NSA.Obj.El q25 → Hom (x s) (x s)) (Space.hom.{1, 2} q7 (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                     (Space.prod.{2, 2} q8 q8))) (Space.hom q13 q154) (fun i => instLawForallHom) (fun i x => instLawForallHom) (fun (i : NSA.Obj.El q1.obj) => fun {X : Slot → HX.Obj C} => fun {r : (s t : Slot) → Hom (X s) (X t)} => fun
                     (w : Wise z r) => fun (s : Slot) => fun (x : NSA.Obj.El q25) => @dite (Hom (X s) (X s)) (Params.Live z s ∧ Notch s x) (@instDecidableAnd (Params.Live z s) (Notch s x) (Classical.propDecidable (Params.Live z s))
                     (Classical.propDecidable (Notch s x))) (fun h => Hom.comp (Hom.inv (Hom.pair (r s (fore s x)) (r s (aft s x))) (q119 w s x h)) (Hom.pair (r s (fore s x)) 0)) (fun h => if Slot.b s ≤ x then Hom.id (X s) else 0)) q156 :))

lemma legal : Legal w.dial := by
  exact (((legal_dial z C).app w.legal_X).app w.legal_r).app (by exact fun I => plot_proof fun i => w)

lemma test (hs : z.Live s) (x : ℝˢ) {a b : (X s).El o}
    (l : ∀ t, t ≤ s → t.b ≤ x → r s t a = r s t b)
    (p : ∀ t, t ≤ s → x ≤ t.a → r s t a = r s t b) : a = b := by
  rcases le_or_gt s.b x with e|e
  · simpa [w.self hs] using l s le_rfl e
  rcases le_or_gt x s.a with f|f
  · simpa [w.self hs] using p s le_rfl f
  have h : Notch s x := ⟨f,e⟩
  apply (w.split hs h).1
  rw [Hom.pair_apply, Hom.pair_apply,
      l _ (fore_le s x) h.seam.1.le, p _ (aft_le s x) h.seam.2.ge]

lemma halves (hs : z.Live s) (h : Notch s x) (a : (X s).El o) :
    r s (fore s x) (w.dial s x a) = r s (fore s x) a ∧
    r s (aft s x) (w.dial s x a) = 0 := by
  rw [dial,dif_pos ⟨hs,h⟩, Hom.comp_apply]
  have := Hom.apply_inv (w.split hs h) (((r s (fore s x)).pair 0) a)
  rw [HX.Obj.El.ext_iff] at this
  simpa only [Hom.pair_apply, Hom.zero_apply, HX.Obj.El.fst_pair, HX.Obj.El.snd_pair] using this

lemma start (h : x ≤ s.a) : w.dial s x = 0 := by
  rw [dial,dif_neg (fun p => (not_lt_of_ge h) p.2.1),if_neg (not_le.mpr (h.trans_lt s.lt))]

lemma finish (h : s.b ≤ x) : w.dial s x = Hom.id _ := by
  rw [dial,dif_neg (fun p => (not_lt_of_ge h) p.2.2),if_pos h]

lemma before (hs : z.Live s) (ht : t ≤ s) (p : t.b ≤ x) (a : (X s).El o) :
    r s t (w.dial s x a) = r s t a := by
  rcases le_or_gt s.b x with e|e
  · rw [w.finish e, Hom.id_apply]
  have l := HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h : Notch s x := ⟨l.1.trans_lt (t.lt.trans_le p), e⟩
  rw [← w.trans hs (fore_le ..) (h.le_fore ht p), Hom.comp_apply, (w.halves hs h a).1,
      Hom.comp_apply]

lemma after (hs : z.Live s) (ht : t ≤ s) (p : x ≤ t.a) (a : (X s).El o) :
    r s t (w.dial s x a) = 0 := by
  rcases le_or_gt x s.a with e|e
  · simp [w.start e]
  have l := HB.subset.mp ((Slot.le_def ..).mp ht).1
  have h : Notch s x := ⟨e,p.trans_lt (t.lt.trans_le l.2)⟩
  rw [← w.trans hs (aft_le ..) (h.le_aft ht p), Hom.comp_apply, (w.halves hs h a).2,
      Hom.apply_zero]

lemma dial_res (hs : z.Live s) (ht : t ≤ s) (x) :
    (r s t).comp (w.dial s x) = (w.dial t x).comp (r s t) := by
  ext a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply w.test (hs.mono ht) x
  · intro u hu p
    rw [w.before (hs.mono ht) hu p]
    rw [← Hom.comp_apply, w.trans hs ht hu, w.before hs (hu.trans ht) p,
        ← Hom.comp_apply, w.trans hs ht hu]
  · intro u hu p
    rw [w.after (hs.mono ht) hu p, ← Hom.comp_apply, w.trans hs ht hu]
    exact w.after hs (hu.trans ht) p a

lemma dial_map {q : ∀ s t, Y s ⟶ₕ Y t} (v : Wise z q)
    (hs : z.Live s) (f : ∀ t, X t ⟶ₕ Y t)
    (comm : ∀ t, t ≤ s → (q s t).comp (f s) = (f t).comp (r s t)) (x) :
    (v.dial s x).comp (f s) = (f s).comp (w.dial s x) := by
  ext a
  rw [Hom.comp_apply,Hom.comp_apply]
  apply v.test hs x
  · intro t ht p
    rw [v.before hs ht p, ← Hom.comp_apply, ← Hom.comp_apply, comm t ht,
        Hom.comp_apply, Hom.comp_apply, w.before hs ht p]
  · intro t ht p
    rw [v.after hs ht p, ← Hom.comp_apply, comm t ht,
        Hom.comp_apply, w.after hs ht p, Hom.apply_zero]

lemma dial_on (hs : z.Live s) : (w.dial s).On s.a s.b where
  legal := w.legal.app (by exact fun I => legal_auto s I)
  left := w.start le_rfl
  right := w.finish le_rfl
  comp x y := by
    ext a
    rw [Hom.comp_apply]
    apply w.test hs x
    · intro t ht p
      rw [w.before hs ht p]
      rcases le_total y x with h|h
      · rw [min_eq_right h]
      · rw [min_eq_left h, w.before hs ht (p.trans h), w.before hs ht p]
    · intro t ht p
      rw [w.after hs ht p, w.after hs ht ((min_le_left x y).trans p)]

lemma notch_rank (hs : z.Live s) (h : Notch s x) :
    (w.dial s x).rank = (X (fore s x)).dim := by
  have surj : (r s (fore s x)).Surjective := by
    intro o a
    obtain ⟨b,hb⟩ := (w.split hs h).2 (a.pair 0)
    exact ⟨b, by simpa using congrArg HX.Obj.El.fst hb⟩
  have ker : (w.dial s x).ker = (r s (fore s x)).ker := by
    ext a
    rw [Hom.mem_ker,Hom.mem_ker]
    constructor
    · intro ha
      rw [← (w.halves hs h a).1,ha,Hom.apply_zero]
    · intro ha
      apply (w.split hs h).1
      simp [(w.halves hs h a).1,(w.halves hs h a).2,ha]
  rw [← surj.rank,Hom.rank,Hom.rank]
  apply add_left_cancel (a := (w.dial s x).ker.dim)
  rw [Hom.dim_ker_add_range, ker, Hom.dim_ker_add_range]

omit w in
lemma slice_diff {P : C.Obj} {r : RadialView P} {a b : ℝˢ} (h : r.On a b)
    (e : x ≤ y) : (r.slice x y).rank + (r x).rank = (r y).rank := by
  have step := (r x).dim_inf_ker_add_image (r y).range
  rw [inf_comm, ← h.range_slice e] at step
  have image : (r x).image (r y).range = (r x).range := by
    rw [Hom.range, ← Hom.image_comp, h.comp, min_eq_left e]
    rfl
  rwa [image] at step

set_option maxHeartbeats 4000000 in
lemma dial_rank (hs : z.Live s) (k : z.G.R)
    (d : ∀ t, t ≤ s → (X t).dim = k * z.G.res t.mu)
    (c : s.Cell x y) :
    ((w.dial s).slice x y).rank = k * z.G.res (s.muOn x y) := by
  have pref (t : ℝˢ) (p : s.a ≤ t) (q : t ≤ s.b) :
      (w.dial s t).rank = k * z.G.res (s.muOn s.a t) := by
    rcases eq_or_lt_of_le p with rfl|lt
    · simp [w.start (le_refl s.a),Slot.muOn_self,Hom.rank]
      ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom, eq_comm]
    rcases eq_or_lt_of_le q with rfl|gt
    · have surj : (Hom.id (X s)).Surjective := by intro _ a; exact ⟨a, by simp⟩
      rw [w.finish le_rfl,surj.rank,d s le_rfl,s.muOn_full]
    have h : Notch s t := ⟨lt,gt⟩
    rw [w.notch_rank hs h, d _ (fore_le ..), fore, h.before.trim_mu h.1]
  apply add_right_cancel (b := (w.dial s x).rank)
  rw [slice_diff (w.dial_on hs) c.2.1, pref x c.1 (c.2.1.trans c.2.2),
      pref y (c.1.trans c.2.1) c.2.2, add_comm, ← mul_add,
      ← Scale.res_add, Slot.muOn_add] <;> (first
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toSettings
                                              let q3 := Slot.muOn s (Slot.a s) x
                                              have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Scale.v (Params.d z)
                                              let q8 := Tropic.Step.one q6
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d z))
                                              let q10 := Scale.v q2.r
                                              have q11 := Tropic.Step.cmp_link q6 q10 q2.bar q8 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9)
                                              let q13 := Tropic.Step.zero q6
                                              have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                                (Tropic.Step.of_zero q6 (Slot.t s) true q12)
                                              let q17 := HB.ell (Slot.I s)
                                              have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.of_zero q6 q17 true q16)
                                              let q20 := Slot.t s * Slot.ell s
                                              have q21 := Tropic.Step.prod_nz q6 (Slot.t s) q17 q20 rfl q15 q19
                                              let q22 := Params.slotCap z
                                              let q23 := Tropic.Step.cost q6 q22
                                              let q24 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                              let q25 := |q3|
                                              let q26 := Tropic.Op.sub q6 q25 q20
                                              let q27 := Params.floorWide z
                                              let q28 := Scale.v q2.h
                                              let q29 := Scale.v q2.G
                                              have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q31 := Tropic.Op.sub q6 (Scale.v ⊥) q24
                                              let q32 := Tropic.Op.sub q6 q25 (Tropic.Op.neg q6 q3)
                                              let q33 := Tropic.Op.sub q6 (Slot.t s) q22
                                              let q34 := Tropic.Op.sub q6 2 q10
                                              let q35 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2
                                                                                 (fun h => Slot.t s) fun h => q17)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q23) (Tropic.fork q6 6 (fun h => q22) fun h => q24)))
                                                                                 (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q26) fun h => q27) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q27) fun h => q7))
                                                                                 (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q7) fun h => q2.bar) (Tropic.fork q6 14 (fun h => q28) fun h => Tropic.Step.cost q6 q28))))
                                                                                 (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q29) fun h => Tropic.Step.cost q6 q29) (Tropic.fork q6 18 (fun h => 2)
                                                fun h => Tropic.Op.sub q6 q8 q17)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q6 22 (fun h => q31) fun h =>
                                                Tropic.Op.neg q6 q3))) (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q13) fun h => q32) (Tropic.fork q6 26 (fun h => q25) fun h => Tropic.Op.sub q6 q25 q3))
                                                (Tropic.fork q6 29 (Tropic.fork q6 28 (fun h => q33) fun h => Tropic.Step.cost q6 q10) (Tropic.fork q6 30 (fun h => q10) fun h => q34)))) }
                                              have q36 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q35 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) (@Eq.refl
                                                (NSA.Obj.El (fixed ℝ)) q20) q21
                                              let q37 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q29 q22) q27) q7) q10
                                              let q38 := Tropic.Mag.join q6 q37 q28
                                              have q39 := Tropic.Mag.leftMark q6 q38 q37 q28 (Tropic.Mag.rootMark q6 q38)
                                              have q40 := Tropic.Mag.leftMark q6 q38 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q29 q22) q27) q7) q10 q39
                                              have q41 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q40)
                                              have q42 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q35 5 q23 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q41)
                                              have q43 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q36) _ q42
                                              let q44 := Scale.v q2.u
                                              have q45 := @Iff.mp _ (¬Tropic.Cmp q6 q44 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                                              let q46 := Tropic.Step.two q6
                                              have q47 := Tropic.Mag.weak q6 q35 q38 q46 q22 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q35 6 q22 23 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 23 5))
                                                (Tropic.spot_intro q6 q35 5 q23 23 rfl rfl) (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q45) (Tropic.Mag.twoMark q6 q38)
                                              have q49 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q35 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                              have q50 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 19 _ 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) q8 _
                                                (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q17))) 2
                                              have q51 := Tropic.spot_intro q6 q35 21 (Scale.v ⊥) 23 rfl rfl
                                              have q52 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q35 22 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 7 q24 23 rfl rfl) _ _ q51 (Tropic.Op.subRow q6 (Scale.v ⊥) q24)
                                              have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 20 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 18 2 23 rfl rfl) _ _
                                                (@Tropic.spot_intro q6 q35 21 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q52
                                              have q54 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q50) _ q53
                                              have q57 := fun (q55 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q17)
                                                (@Tropic.Step.sign_cover q6 _ q55))
                                              have q58 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q35 19 _ 23 rfl rfl) (Classical.byContradiction q57)
                                              have q59 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19)) q58 2
                                              have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q54) _ q59
                                              have q61 := Tropic.spot_intro q6 q35 20 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                              have q62 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                              have q64 := @Iff.mp _ (Tropic.Good q6 false false q31) (Tropic.Op.eqSub q6 (Scale.v ⊥) q24) rfl
                                              have q65 := Tropic.Lin.ofGood q6 q35 true q17 true q31 (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.spot_intro q6 q35 22 q31 23 rfl rfl) (Tropic.Step.of_zero _ _ true q64)
                                              have q69 := fun (q48 : ¬Tropic.Promo q6 true q17 q24) => have q63 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 7 q24 23 rfl rfl) q48 :); have q66 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20))
                                                (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q61 q62) _ q66 :); (Tropic.Lin.finish q6 q35 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1)
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20))
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))))
                                                                                                         (Tropic.Lin.plus _ _ _ _ _ q60 _ q67) 1 (@Tropic.checked q6 q35 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos
                                                (Slot.I s))) :)
                                              have q70 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69)
                                              have q71 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 7 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                (Tropic.Step.cmp_link _ q46 _ _ q70 q19) (Tropic.Mag.twoMark q6 q38)
                                              have q72 := Tropic.Mag.plus _ _ _ _ q43 _ (Tropic.Mag.plus _ _ _ _ q47 _ q71)
                                              have q73 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 7 q24 23 rfl rfl) q70 q19 (Tropic.Mag.twoMark q6 q38)
                                              have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q35 q32 _ (@Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 23 _ 23 rfl rfl) q25 _
                                                (@Tropic.spot_intro q6 q35 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 _)) _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q26 _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) q20 _
                                                (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q25 _ (@Tropic.spot_intro q6 q35 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q20)))
                                              have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 23 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q13 _
                                                (@Tropic.spot_intro q6 q35 24 q13 23 rfl rfl) (@Tropic.Op.negRow q6 q3))) _ q75
                                              have q77 := Tropic.Lin.ofGood _ _ false q3 true _ _ (Tropic.spot_intro q6 q35 24 q13 23 rfl rfl) rfl
                                              have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q77
                                              have q80 := Tropic.Mag.plus _ _ _ _ q42 _ (@Tropic.Mag.plus q6 q35 q38 _ q47 _ (@Tropic.Mag.marked q6 q35 q38 q10 _ (@Tropic.spot_intro q6 q35 29 _ 23 rfl rfl)
                                                (@Tropic.Mag.rightMark q6 q38 _ q10 q39)))
                                              have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 q38 _ (@Tropic.Mag.ofUnit q6 q35 q38 _ (@Tropic.Mag.ofOne q6 q35 _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl))) _
                                                (Tropic.Mag.ofUnit _ _ q38 _ q36)) _ q80
                                              have q83 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzPlus q6 q35 _ q50 _ (@Tropic.Lin.radd q6 q35 q34 _ (@Tropic.spot_intro q6 q35 31 q34 23 rfl rfl) q10 _
                                                (Tropic.spot_intro q6 q35 30 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 18 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
                                              have q86 := @Iff.mp _ (Tropic.Good q6 true true q34) (Tropic.Op.leSub q6 2 q10) (Scale.two_le q2.r)
                                              have q87 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q35 31 q34 23 rfl rfl) q86
                                              have q88 := Tropic.Lin.plus q6 q35 true q17 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) q87
                                              have q90 := fun (q82 : ¬Tropic.Promo q6 true q17 q10) => have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 30 q10 23 rfl rfl) q82 :);
                                                have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))) q84 :);
                                                (Tropic.Lin.finish q6 q35 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot (Nat.pow 23 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))))) (Tropic.Lin.plus _ _ _ _ _ q85 _ q88) 1
                                                   (@Tropic.checked q6 q35 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                              have q91 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q90)
                                              have q92 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 30 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 29 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q10)
                                                (Tropic.Step.cmp_link _ q46 _ _ q91 q19) (Tropic.Mag.twoMark q6 q38)
                                              have q93 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 30 q10 23 rfl rfl) q91 q19 (Tropic.Mag.twoMark q6 q38)
                                              have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 23 _ 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q13 _
                                                (Tropic.spot_intro q6 q35 24 q13 23 rfl rfl) (@Tropic.Op.negRow q6 q3)) _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 _ _ (@Tropic.spot_intro q6 q35 27 _ 23 rfl rfl) q3 _
                                                (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q25 _ (@Tropic.spot_intro q6 q35 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q3)))
                                              have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q35 _ (@Tropic.Lin.radd q6 q35 q32 _ (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 23 _ 23 rfl rfl) q25 _
                                                (@Tropic.spot_intro q6 q35 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 _))) _ (@Tropic.Lin.rzTimes q6 q35 _ (@Tropic.Lin.radd q6 q35 q26 _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) q20 _
                                                (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q25 _ (@Tropic.spot_intro q6 q35 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q20)) 2)
                                              have q98 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)
                                              have q99 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                              have q100 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q6 q35 24 q13 23 rfl rfl) q99
                                              have q101 := Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 23 24)) q100
                                              have q104 := @Iff.mp (q25 ≤ Slot.mu s) (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q25 q20) (Slot.abs_muOn s (Slot.a s) x)
                                              have q105 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) q104
                                              have q106 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q105 2
                                              have q107 := Tropic.Lin.ofGood _ _ true q32 false _ _ (@Tropic.spot_intro q6 q35 27 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                              have q119 := @Iff.mp _ (Tropic.Good q6 true true q33) (Tropic.Op.leSub q6 (Slot.t s) q22) (And.right (@And.right _ _ hs))
                                              have q120 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q35 28 q33 23 rfl rfl) q119
                                              have q124 := fun (q117 : ¬Tropic.Promo q6 true (Slot.t s) q22) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q35 6 q22 23 rfl rfl) q117 :);
                                                have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) q120 :);
                                                have q122 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ _ _ (@Tropic.Lin.radd q6 q35 q33 _ (@Tropic.spot_intro q6 q35 28 q33 23 rfl rfl) q22 _
                                                (Tropic.spot_intro q6 q35 6 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ q121 :);
                                                (Tropic.Lin.finish q6 q35 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q35 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) q122 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                              have q125 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q124)
                                              have q126 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 6 q22 23 rfl rfl) q125 q15 (Tropic.Mag.twoMark q6 q38)
                                              have q130 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q27 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                                              have q131 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl)
                                              have q132 := Tropic.spot_intro q6 q35 10 (Tropic.Step.cost q6 q27) 23 rfl rfl
                                              have q133 := Tropic.Mag.marked _ _ _ _ _ q132 (@Tropic.Mag.rightMark q6 q38 _ q27 (Tropic.Mag.leftMark _ _ _ _ q40))
                                              have q134 := @Iff.mp _ (¬Tropic.Cmp q6 q44 q27 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                                              have q135 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 9 q27 23 rfl rfl) _ _ q132 (Tropic.Step.cost_lb q6 q27) (Tropic.Step.cmp_z _ _ _ _ q134) (Tropic.Mag.twoMark q6 q38)
                                              have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q131) _ (Tropic.Mag.plus _ _ _ _ q133 _ q135)
                                              have q137 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 9 q27 23 rfl rfl) q130 q11 _ q136 (@Tropic.checked q6 q35 _ 23 rfl rfl)
                                              have q138 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                                              have q139 := Tropic.spot_intro q6 q35 12 (Tropic.Step.cost q6 q7) 23 rfl rfl
                                              have q140 := Tropic.Mag.marked _ _ _ _ _ q139 (@Tropic.Mag.rightMark q6 q38 _ q7 q40)
                                              have q141 := @Iff.mp _ (¬Tropic.Cmp q6 q44 q7 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d z))
                                              have q142 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 11 q7 23 rfl rfl) _ _ q139 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q141) (Tropic.Mag.twoMark q6 q38)
                                              have q143 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q131) _ (Tropic.Mag.plus _ _ _ _ q140 _ q142)
                                              have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 11 q7 23 rfl rfl) q138 q11 _ q143 (@Tropic.checked q6 q35 _ 23 rfl rfl)
                                              have q147 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q38)
                                              have q148 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q35 15 _ 23 rfl rfl) q147
                                              have q149 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q28 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                              have q150 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 14 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q28)
                                                (Tropic.Step.cmp_z _ _ _ _ q149) (Tropic.Mag.twoMark q6 q38)
                                              have q151 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q131) _ (Tropic.Mag.plus _ _ _ _ q148 _ q150)
                                              have q152 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 14 q28 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                (@And.right _ _ q4))) q11 _ q151 (@Tropic.checked q6 q35 _ 23 rfl rfl)
                                              have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q35 17 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q41)
                                              have q154 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q29 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                              have q155 := Tropic.Mag.weak _ _ _ q46 _ _ (Tropic.spot_intro q6 q35 16 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 17 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q29)
                                                (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q6 q38)
                                              have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q131) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
                                              have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 16 q29 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                (@And.right _ _ q4))) q11 _ q156 (@Tropic.checked q6 q35 _ 23 rfl rfl)
                                              have q176 := Tropic.Lin.ofGood _ _ true q26 false _ _ (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) (@Tropic.Op.maxY q6 q3 _)
                                              have q180 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q6 q35 27 _ 23 rfl rfl) (@Tropic.Op.maxX q6 q3 _)
                                              have q182 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q35 24 q13 23 rfl rfl) q99
                                              have q183 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q35 _ q26 _ (Tropic.Lin.rzPlus _ _ _ q96 _ q97)) (Tropic.Pack.spot (Nat.pow 23 24)) q182
                                              have q192 := Tropic.checked q6 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) 23 rfl rfl
                                              have q197 := fun (q1 : ¬Scale.Mod q2.G q3) => have q159 := (fun (q79 : Tropic.Cmp q6 q46 q3 q32) => have q94 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) q79 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) (Tropic.Mag.twoMark q6 q38) :); have q112 := (fun (q109 : Tropic.Good q6 true true q32) =>
                                                have q110 := (Tropic.Step.sign_zero _ q32 (@Tropic.Op.maxY q6 q3 _) q109 :); (Tropic.Step.cmp_link _ _ _ _ q79 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) q110 :) :); have q114 := (fun
                                                (q95 : ¬Tropic.Cmp q6 q46 q32 q20) => have q102 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q95 :); have q103 := (Tropic.Lin.times _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q102 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27)) q107 _ (Tropic.Lin.plus _ _ _ _ _ q103 _ q106) :);
                                                (Tropic.Lin.finish q6 q35 true q32 true (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) 2)))
                                                (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)
                                                (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q101 _ q108) 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) q112 :) :);
                                                have q115 := (Tropic.Step.cmp_link _ _ _ _ q79 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) (Classical.byContradiction q114) q115 (Tropic.Mag.twoMark q6 q38) :); have q127 := (Tropic.Mag.plus _ _ _ _ q94 _
                                                (Tropic.Mag.plus _ _ _ _ q116 _ q126) :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q92 _ q93) _ q127 :); have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q81 _ q128) (@Tropic.checked q6 q35 _ 23 rfl rfl) :);
                                                have q145 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q137) q144 :); have q146 := (Tropic.Mag.joinOut _ _ _ _ q145 (@Tropic.Mag.forceOut q6 q35 q38 q7 q8 _
                                                (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q35 q38 q10 _ _ (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q8 _
                                                (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q38 _ q10 q39)) (@Tropic.checked q6 q35 _ 23 rfl rfl)) :);
                                                have q158 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q146 q152) q157 :); (Tropic.Mag.finish _ _ q158 :) :); have q160 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                (Tropic.spot_intro q6 q35 25 q32 23 rfl rfl) q159 :); have q167 := (fun (q161 : Tropic.Cmp q6 q46 q3 q20) => have q162 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q35 q38 _
                                                (Tropic.Mag.ofUnit _ _ q38 _ q36) _ (@Tropic.Mag.plus q6 q35 q38 _ q42 _ q47)) _ (@Tropic.Mag.plus q6 q35 q38 _ (@Tropic.Mag.plus q6 q35 q38 _ q71 _ q73) _ (@Tropic.Mag.plus q6 q35 q38 _
                                                (@Tropic.Mag.weak q6 q35 q38 q46 q3 _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q161 (Tropic.Step.cmp_z q6 q29 q3 q8 q1)
                                                (Tropic.Mag.twoMark q6 q38)) _ q126)) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q1 q11 _ q162
                                                (@Tropic.checked q6 q35 _ 23 rfl rfl) :); have q164 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q163 q137) q144 :); have q165 := (Tropic.Mag.joinOut _ _ _ _ q164
                                                (@Tropic.Mag.forceOut q6 q35 q38 q7 q8 _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q35 q38 q10 _ _
                                                (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q38 _ q10 q39))
                                                (@Tropic.checked q6 q35 _ 23 rfl rfl)) :); have q166 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q165 q152) q157 :); (Tropic.Mag.finish _ _ q166 :) :);
                                                have q168 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q167 :); have q173 := (fun (q74 : ¬Tropic.Cmp q6 q46 q3 q26) =>
                                                have q169 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) q74 :); have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q168
                                                (Tropic.Pack.spot (Nat.pow 23 8)) q169 :); have q171 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q160 _ q170 :); (Tropic.Lin.finish q6 q35 false q3 true
                                                (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q78 _ q171) 0 (@Tropic.checked q6 q35 _ 23 rfl rfl) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :) :); have q174 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) (Classical.byContradiction q173) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) (Tropic.Mag.twoMark q6 q38) :);
                                                have q186 := (fun (q184 : Tropic.Good q6 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q173) (Tropic.Step.cmp_z q6 q29 q3 q8 q1)
                                                (Tropic.Step.sign_zero _ _ q184 q104) :); have q188 := (fun (q175 : ¬Tropic.Cmp q6 q46 q26 q20) => have q177 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) q175 :); have q178 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q177 2 :);
                                                have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 25)) q176 _ q178 :); have q181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27)) q180 _ q179 :);
                                                (Tropic.Lin.finish q6 q35 true q26 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) 2)))
                                                (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q183 _ q181) 1 (@Tropic.checked q6 q35 _ 23 rfl rfl) q186 :) :); have q189 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q173) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :); have q190 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q35 8 q26 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q35 4 q20 23 rfl rfl) (Classical.byContradiction q188) q189 (Tropic.Mag.twoMark q6 q38) :); have q191 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q73 _ q174) _
                                                (Tropic.Mag.plus _ _ _ _ q126 _ q190) :); have q193 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q35 1 q3 23 rfl rfl) q1 q11 _
                                                (Tropic.Mag.plus _ _ _ _ q72 _ q191) q192 :); have q194 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q193 q137) q144 :); have q195 := (Tropic.Mag.joinOut _ _ _ _ q194
                                                (@Tropic.Mag.forceOut q6 q35 q38 q7 q8 _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q35 q38 q10 _ _
                                                (@Tropic.spot_intro q6 q35 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q35 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q38 _ q10 q39))
                                                (@Tropic.checked q6 q35 _ 23 rfl rfl)) :); have q196 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q195 q152) q157 :); (Tropic.Mag.finish _ _ q196 :)
                                              exact Classical.byContradiction q197)
                                           | (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toSettings
                                              let q3 := Slot.muOn s x y
                                              have q4 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                              have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                              let q7 := Scale.v (Params.d z)
                                              let q8 := Tropic.Step.one q6
                                              have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q2.bar q8) (@Iff.refl _) (@And.right _ _ (@Params.gaps_d z))
                                              let q10 := Scale.v q2.r
                                              have q11 := Tropic.Step.cmp_link q6 q10 q2.bar q8 (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9)
                                              let q13 := Tropic.Step.zero q6
                                              have q15 := fun (q12 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)
                                                (Tropic.Step.of_zero q6 (Slot.t s) true q12)
                                              let q17 := HB.ell (Slot.I s)
                                              have q19 := fun (q16 : Tropic.Good q6 false false q17) => @Iff.mp (0 < q17) (¬Tropic.Good q6 true true q17) (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))
                                                (Tropic.Step.of_zero q6 q17 true q16)
                                              let q20 := Slot.t s * Slot.ell s
                                              have q21 := Tropic.Step.prod_nz q6 (Slot.t s) q17 q20 rfl q15 q19
                                              let q22 := Params.slotCap z
                                              let q23 := Tropic.Step.cost q6 q22
                                              let q24 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                              let q25 := |q3|
                                              let q26 := Tropic.Op.sub q6 q25 q20
                                              let q27 := Params.floorWide z
                                              let q28 := Scale.v q2.h
                                              let q29 := Scale.v q2.G
                                              have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                              let q31 := Tropic.Op.sub q6 (Scale.v ⊥) q24
                                              let q32 := Tropic.Op.neg q6 q3
                                              let q33 := Tropic.Op.sub q6 q25 q32
                                              let q34 := Tropic.Op.sub q6 (Slot.t s) q22
                                              let q35 := Tropic.Op.sub q6 2 q10
                                              let q36 : (Tropic.Basis q6) := { base := 23, env := Tropic.fork q6 15 (Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2
                                                                                 (fun h => Slot.t s) fun h => q17)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q20) fun h => q23) (Tropic.fork q6 6 (fun h => q22) fun h => q24)))
                                                                                 (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q26) fun h => q27) (Tropic.fork q6 10 (fun h => Tropic.Step.cost q6 q27) fun h => q7))
                                                                                 (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => Tropic.Step.cost q6 q7) fun h => q2.bar) (Tropic.fork q6 14 (fun h => q28) fun h => Tropic.Step.cost q6 q28))))
                                                                                 (Tropic.fork q6 23 (Tropic.fork q6 19 (Tropic.fork q6 17 (Tropic.fork q6 16 (fun h => q29) fun h => Tropic.Step.cost q6 q29) (Tropic.fork q6 18 (fun h => 2)
                                                fun h => Tropic.Op.sub q6 q8 q17)) (Tropic.fork q6 21 (Tropic.fork q6 20 (fun h => Tropic.Op.sub q6 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q6 22 (fun h => q31) fun h => q32)))
                                                (Tropic.fork q6 27 (Tropic.fork q6 25 (Tropic.fork q6 24 (fun h => q13) fun h => q33) (Tropic.fork q6 26 (fun h => q25) fun h => Tropic.Op.sub q6 q25 q3)) (Tropic.fork q6 29 (Tropic.fork q6 28
                                                (fun h => q34) fun h => Tropic.Step.cost q6 q10) (Tropic.fork q6 30 (fun h => q10) fun h => q35)))) }
                                              have q37 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q36 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) (@Eq.refl
                                                (NSA.Obj.El (fixed ℝ)) q20) q21
                                              let q38 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q29 q22) q27) q7) q10
                                              let q39 := Tropic.Mag.join q6 q38 q28
                                              have q40 := Tropic.Mag.leftMark q6 q39 q38 q28 (Tropic.Mag.rootMark q6 q39)
                                              have q41 := Tropic.Mag.leftMark q6 q39 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q29 q22) q27) q7) q10 q40
                                              have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                                              have q43 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q36 5 q23 23 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q42)
                                              have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q37) _ q43
                                              let q45 := Scale.v q2.u
                                              have q46 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q22 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                                              let q47 := Tropic.Step.two q6
                                              have q48 := Tropic.Mag.weak q6 q36 q39 q47 q22 (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.spot_intro q6 q36 6 q22 23 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 23 5))
                                                (Tropic.spot_intro q6 q36 5 q23 23 rfl rfl) (Tropic.Step.cost_lb q6 q22) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q6 q39)
                                              have q50 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q36 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.Op.castRow q6 2)
                                              have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 19 _ 23 rfl rfl) q17 _ (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) q8 _
                                                (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) (@Tropic.Op.subRow q6 q8 q17))) 2
                                              have q52 := Tropic.spot_intro q6 q36 21 (Scale.v ⊥) 23 rfl rfl
                                              have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q36 22 q31 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 7 q24 23 rfl rfl) _ _ q52 (Tropic.Op.subRow q6 (Scale.v ⊥) q24)
                                              have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 20 _ 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 18 2 23 rfl rfl) _ _
                                                (@Tropic.spot_intro q6 q36 21 _ 23 rfl rfl) (@Tropic.Op.subRow q6 _ _))) _ q53
                                              have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q51) _ q54
                                              have q58 := fun (q56 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q8 q17)) => @Iff.mp (q17 < 1) _ (Tropic.Op.ltNot q6 q17 q8) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q8 q17)
                                                (@Tropic.Step.sign_cover q6 _ q56))
                                              have q59 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q6 q36 19 _ 23 rfl rfl) (Classical.byContradiction q58)
                                              have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 19)) q59 2
                                              have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q55) _ q60
                                              have q62 := Tropic.spot_intro q6 q36 20 (Tropic.Op.sub q6 (Scale.v ⊥) 2) 23 rfl rfl
                                              have q63 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q6 _ _) Scale.v_bot)
                                              have q65 := @Iff.mp _ (Tropic.Good q6 false false q31) (Tropic.Op.eqSub q6 (Scale.v ⊥) q24) rfl
                                              have q66 := Tropic.Lin.ofGood q6 q36 true q17 true q31 (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.spot_intro q6 q36 22 q31 23 rfl rfl) (Tropic.Step.of_zero _ _ true q65)
                                              have q70 := fun (q49 : ¬Tropic.Promo q6 true q17 q24) => have q64 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 7 q24 23 rfl rfl) q49 :); have q67 := (Tropic.Lin.plus _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q64 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 20))
                                                (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q62 q63) _ q67 :); (Tropic.Lin.finish q6 q36 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1)
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                         (Nat.pow 23 0))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20))
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.spot (Nat.pow 23 22)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))))))
                                                                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 20)) (Tropic.Pack.plus
                                                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 22))))))
                                                                                                         (Tropic.Lin.plus _ _ _ _ _ q61 _ q68) 1 (@Tropic.checked q6 q36 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos
                                                (Slot.I s))) :)
                                              have q71 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q70)
                                              have q72 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 7 q24 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                (Tropic.Step.cmp_link _ q47 _ _ q71 q19) (Tropic.Mag.twoMark q6 q39)
                                              have q73 := Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q48 _ q72)
                                              have q74 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 7 q24 23 rfl rfl) q71 q19 (Tropic.Mag.twoMark q6 q39)
                                              have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 23 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 26 q25 23 rfl rfl)
                                                (Tropic.Op.subRow q6 q25 q32)
                                              have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q26 _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) q20 _
                                                (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q25 _ (Tropic.spot_intro q6 q36 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q20)))
                                              have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 q32 _ (@Tropic.spot_intro q6 q36 23 q32 23 rfl rfl) q3 _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q13 _
                                                (@Tropic.spot_intro q6 q36 24 q13 23 rfl rfl) (@Tropic.Op.negRow q6 q3))) _ q77
                                              have q79 := Tropic.Lin.ofGood _ _ false q3 true _ _ (Tropic.spot_intro q6 q36 24 q13 23 rfl rfl) rfl
                                              have q80 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q3 _ q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))) q79
                                              have q82 := Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.plus q6 q36 q39 _ q48 _ (@Tropic.Mag.marked q6 q36 q39 q10 _ (@Tropic.spot_intro q6 q36 29 _ 23 rfl rfl)
                                                (@Tropic.Mag.rightMark q6 q39 _ q10 q40)))
                                              have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q36 q39 _ (@Tropic.Mag.ofUnit q6 q36 q39 _ (@Tropic.Mag.ofOne q6 q36 _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl))) _
                                                (Tropic.Mag.ofUnit _ _ q39 _ q37)) _ q82
                                              have q85 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzPlus q6 q36 _ q51 _ (@Tropic.Lin.radd q6 q36 q35 _ (@Tropic.spot_intro q6 q36 31 q35 23 rfl rfl) q10 _
                                                (Tropic.spot_intro q6 q36 30 q10 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 18 2 23 rfl rfl) (@Tropic.Op.subRow q6 _ q10)))
                                              have q88 := @Iff.mp _ (Tropic.Good q6 true true q35) (Tropic.Op.leSub q6 2 q10) (Scale.two_le q2.r)
                                              have q89 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q6 q36 31 q35 23 rfl rfl) q88
                                              have q90 := Tropic.Lin.plus q6 q36 true q17 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))) q89
                                              have q92 := fun (q84 : ¬Tropic.Promo q6 true q17 q10) => have q86 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 30 q10 23 rfl rfl) q84 :);
                                                have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 30))) q86 :);
                                                (Tropic.Lin.finish q6 q36 true q17 true (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) 2) (Tropic.Pack.plus
                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 31)) (Tropic.Pack.spot (Nat.pow 23 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 18)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 19)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 31))))) (Tropic.Lin.plus _ _ _ _ _ q87 _ q90) 1
                                                   (@Tropic.checked q6 q36 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 q17) (HB.ell_pos (Slot.I s))) :)
                                              have q93 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q92)
                                              have q94 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 30 q10 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 29 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q10)
                                                (Tropic.Step.cmp_link _ q47 _ _ q93 q19) (Tropic.Mag.twoMark q6 q39)
                                              have q95 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 3 q17 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 30 q10 23 rfl rfl) q93 q19 (Tropic.Mag.twoMark q6 q39)
                                              have q98 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q36 23 q32 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 24 q13 23 rfl rfl)
                                                (Tropic.Op.negRow q6 q3)
                                              have q99 := Tropic.Lin.rzPlus _ _ _ q98 _ (@Tropic.Lin.rzNeg q6 q36 _ (@Tropic.Lin.radd q6 q36 _ _ (@Tropic.spot_intro q6 q36 27 _ 23 rfl rfl) q3 _
                                                (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q25 _ (Tropic.spot_intro q6 q36 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q3)))
                                              have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q36 _ q76) _ (@Tropic.Lin.rzTimes q6 q36 _ (@Tropic.Lin.radd q6 q36 q26 _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) q20 _
                                                (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q25 _ (Tropic.spot_intro q6 q36 26 q25 23 rfl rfl) (@Tropic.Op.subRow q6 q25 q20)) 2)
                                              have q101 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q100)
                                              have q102 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                              have q103 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q36 24 q13 23 rfl rfl) q102
                                              have q104 := Tropic.Lin.plus _ _ _ _ _ q101 (Tropic.Pack.spot (Nat.pow 23 24)) q103
                                              have q107 := @Iff.mp (q25 ≤ Slot.mu s) (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q25 q20) (Slot.abs_muOn s x y)
                                              have q108 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) q107
                                              have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) q108 2
                                              have q110 := Tropic.Lin.ofGood _ _ true q33 false _ _ (@Tropic.spot_intro q6 q36 27 _ 23 rfl rfl) (Tropic.Op.maxX q6 q3 q32)
                                              have q122 := @Iff.mp _ (Tropic.Good q6 true true q34) (Tropic.Op.leSub q6 (Slot.t s) q22) (And.right (@And.right _ _ hs))
                                              have q123 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q6 q36 28 q34 23 rfl rfl) q122
                                              have q127 := fun (q120 : ¬Tropic.Promo q6 true (Slot.t s) q22) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q36 6 q22 23 rfl rfl) q120 :);
                                                have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))) q123 :);
                                                have q125 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q36 _ _ _ (@Tropic.Lin.radd q6 q36 q34 _ (@Tropic.spot_intro q6 q36 28 q34 23 rfl rfl) q22 _
                                                (Tropic.spot_intro q6 q36 6 q22 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 2 (Slot.t s) 23 rfl rfl) (@Tropic.Op.subRow q6 _ q22))) _ q124 :);
                                                (Tropic.Lin.finish q6 q36 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q6 q36 2 (Slot.t s) 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 23 28)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 28))))) q125 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                              have q128 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q127)
                                              have q129 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 2 (Slot.t s) 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 6 q22 23 rfl rfl) q128 q15 (Tropic.Mag.twoMark q6 q39)
                                              have q133 := @Iff.mp _ (¬Tropic.Cmp q6 q22 q27 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_slotCap z)))
                                              have q134 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl)
                                              have q135 := Tropic.spot_intro q6 q36 10 (Tropic.Step.cost q6 q27) 23 rfl rfl
                                              have q136 := Tropic.Mag.marked _ _ _ _ _ q135 (@Tropic.Mag.rightMark q6 q39 _ q27 (Tropic.Mag.leftMark _ _ _ _ q41))
                                              have q137 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q27 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                                              have q138 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 9 q27 23 rfl rfl) _ _ q135 (Tropic.Step.cost_lb q6 q27) (Tropic.Step.cmp_z _ _ _ _ q137) (Tropic.Mag.twoMark q6 q39)
                                              have q139 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q134) _ (Tropic.Mag.plus _ _ _ _ q136 _ q138)
                                              have q140 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 9 q27 23 rfl rfl) q133 q11 _ q139 (@Tropic.checked q6 q36 _ 23 rfl rfl)
                                              have q141 := @Iff.mp _ (¬Tropic.Cmp q6 q27 q7 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Params.gaps_floorWide z)))
                                              have q142 := Tropic.spot_intro q6 q36 12 (Tropic.Step.cost q6 q7) 23 rfl rfl
                                              have q143 := Tropic.Mag.marked _ _ _ _ _ q142 (@Tropic.Mag.rightMark q6 q39 _ q7 q41)
                                              have q144 := @Iff.mp _ (¬Tropic.Cmp q6 q45 q7 q8) (@Iff.refl _) (@And.left _ _ (@Params.gaps_d z))
                                              have q145 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 11 q7 23 rfl rfl) _ _ q142 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q144) (Tropic.Mag.twoMark q6 q39)
                                              have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q134) _ (Tropic.Mag.plus _ _ _ _ q143 _ q145)
                                              have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 11 q7 23 rfl rfl) q141 q11 _ q146 (@Tropic.checked q6 q36 _ 23 rfl rfl)
                                              have q150 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q39)
                                              have q151 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q36 15 _ 23 rfl rfl) q150
                                              have q152 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q28 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q4))
                                              have q153 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 14 q28 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 15 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q28)
                                                (Tropic.Step.cmp_z _ _ _ _ q152) (Tropic.Mag.twoMark q6 q39)
                                              have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q134) _ (Tropic.Mag.plus _ _ _ _ q151 _ q153)
                                              have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 14 q28 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                (@And.right _ _ q4))) q11 _ q154 (@Tropic.checked q6 q36 _ 23 rfl rfl)
                                              have q156 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q36 17 _ 23 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q42)
                                              have q157 := @Iff.mp _ (¬Tropic.Cmp q6 q28 q29 q8) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q4))
                                              have q158 := Tropic.Mag.weak _ _ _ q47 _ _ (Tropic.spot_intro q6 q36 16 q29 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 17 _ 23 rfl rfl) (Tropic.Step.cost_lb q6 q29)
                                                (Tropic.Step.cmp_z _ _ _ _ q157) (Tropic.Mag.twoMark q6 q39)
                                              have q159 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q39 _ q134) _ (Tropic.Mag.plus _ _ _ _ q156 _ q158)
                                              have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 16 q29 23 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                (@And.right _ _ q4))) q11 _ q159 (@Tropic.checked q6 q36 _ 23 rfl rfl)
                                              have q179 := Tropic.Lin.ofGood _ _ true q26 false _ _ (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) (Tropic.Op.maxY q6 q3 q32)
                                              have q183 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro q6 q36 27 _ 23 rfl rfl) (Tropic.Op.maxX q6 q3 q32)
                                              have q185 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q36 24 q13 23 rfl rfl) q102
                                              have q186 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q36 _ q26 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q100)) (Tropic.Pack.spot (Nat.pow 23 24)) q185
                                              have q195 := Tropic.checked q6 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))))) 23 rfl rfl
                                              have q200 := fun (q1 : ¬Scale.Mod q2.G q3) => have q162 := (fun (q81 : Tropic.Cmp q6 q47 q3 q33) => have q96 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) q81 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) (Tropic.Mag.twoMark q6 q39) :); have q115 := (fun (q112 : Tropic.Good q6 true true q33) =>
                                                have q113 := (Tropic.Step.sign_zero _ q33 (Tropic.Op.maxY q6 q3 q32) q112 :); (Tropic.Step.cmp_link _ _ _ _ q81 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) q113 :) :); have q117 := (fun
                                                (q97 : ¬Tropic.Cmp q6 q47 q33 q20) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q97 :); have q106 := (Tropic.Lin.times _ _ _ _
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q105 2 :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27)) q110 _ (Tropic.Lin.plus _ _ _ _ _ q106 _ q109) :);
                                                (Tropic.Lin.finish q6 q36 true q33 true (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) 2)))
                                                (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) 2)
                                                (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q111) 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) q115 :) :);
                                                have q118 := (Tropic.Step.cmp_link _ _ _ _ q81 (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :); have q119 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) (Classical.byContradiction q117) q118 (Tropic.Mag.twoMark q6 q39) :); have q130 := (Tropic.Mag.plus _ _ _ _ q96 _
                                                (Tropic.Mag.plus _ _ _ _ q119 _ q129) :); have q131 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q94 _ q95) _ q130 :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q83 _ q131) (@Tropic.checked q6 q36 _ 23 rfl rfl) :);
                                                have q148 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q140) q147 :); have q149 := (Tropic.Mag.joinOut _ _ _ _ q148 (@Tropic.Mag.forceOut q6 q36 q39 q7 q8 _
                                                (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q36 q39 q10 _ _ (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q8 _
                                                (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q39 _ q10 q40)) (@Tropic.checked q6 q36 _ 23 rfl rfl)) :);
                                                have q161 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q149 q155) q160 :); (Tropic.Mag.finish _ _ q161 :) :); have q163 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                (Tropic.spot_intro q6 q36 25 q33 23 rfl rfl) q162 :); have q170 := (fun (q164 : Tropic.Cmp q6 q47 q3 q20) => have q165 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q36 q39 _
                                                (Tropic.Mag.ofUnit _ _ q39 _ q37) _ (@Tropic.Mag.plus q6 q36 q39 _ q43 _ q48)) _ (@Tropic.Mag.plus q6 q36 q39 _ (@Tropic.Mag.plus q6 q36 q39 _ q72 _ q74) _ (@Tropic.Mag.plus q6 q36 q39 _
                                                (@Tropic.Mag.weak q6 q36 q39 q47 q3 _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q20 _ (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q164 (Tropic.Step.cmp_z q6 q29 q3 q8 q1)
                                                (Tropic.Mag.twoMark q6 q39)) _ q129)) :); have q166 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q1 q11 _ q165
                                                (@Tropic.checked q6 q36 _ 23 rfl rfl) :); have q167 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q166 q140) q147 :); have q168 := (Tropic.Mag.joinOut _ _ _ _ q167
                                                (@Tropic.Mag.forceOut q6 q36 q39 q7 q8 _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q36 q39 q10 _ _
                                                (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q39 _ q10 q40))
                                                (@Tropic.checked q6 q36 _ 23 rfl rfl)) :); have q169 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q168 q155) q160 :); (Tropic.Mag.finish _ _ q169 :) :);
                                                have q171 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q170 :); have q176 := (fun (q75 : ¬Tropic.Cmp q6 q47 q3 q26) =>
                                                have q172 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) q75 :); have q173 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) q171
                                                (Tropic.Pack.spot (Nat.pow 23 8)) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) q163 _ q173 :); (Tropic.Lin.finish q6 q36 false q3 true
                                                (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24))))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 25))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 8)))))
                                                (Tropic.Lin.plus _ _ _ _ _ q80 _ q174) 0 (@Tropic.checked q6 q36 _ 23 rfl rfl) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :) :); have q177 := (Tropic.Mag.weak _ _ _ _ _ _
                                                (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) (Classical.byContradiction q176) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) (Tropic.Mag.twoMark q6 q39) :);
                                                have q189 := (fun (q187 : Tropic.Good q6 true false q26) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q176) (Tropic.Step.cmp_z q6 q29 q3 q8 q1)
                                                (Tropic.Step.sign_zero _ _ q187 q107) :); have q191 := (fun (q178 : ¬Tropic.Cmp q6 q47 q26 q20) => have q180 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) q178 :); have q181 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) q180 2 :);
                                                have q182 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 25)) q179 _ q181 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 27)) q183 _ q182 :);
                                                (Tropic.Lin.finish q6 q36 true q26 false (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 23)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 24)))) (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.spot (Nat.pow 23 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))))
                                                (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 26)))) 2)))
                                                (Tropic.Pack.spot (Nat.pow 23 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 27)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 25)) (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 23 4))) 2)))) (Tropic.Lin.plus _ _ _ _ _ q186 _ q184) 1 (@Tropic.checked q6 q36 _ 23 rfl rfl) q189 :) :); have q192 := (Tropic.Step.cmp_link _ _ _ _
                                                (Classical.byContradiction q176) (Tropic.Step.cmp_z q6 q29 q3 q8 q1) :); have q193 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q36 8 q26 23 rfl rfl) _ _
                                                (Tropic.spot_intro q6 q36 4 q20 23 rfl rfl) (Classical.byContradiction q191) q192 (Tropic.Mag.twoMark q6 q39) :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q74 _ q177) _
                                                (Tropic.Mag.plus _ _ _ _ q129 _ q193) :); have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (Tropic.spot_intro q6 q36 1 q3 23 rfl rfl) q1 q11 _
                                                (Tropic.Mag.plus _ _ _ _ q73 _ q194) q195 :); have q197 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q196 q140) q147 :); have q198 := (Tropic.Mag.joinOut _ _ _ _ q197
                                                (@Tropic.Mag.forceOut q6 q36 q39 q7 q8 _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) _ _ (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q9 q11 _ (@Tropic.Mag.weak q6 q36 q39 q10 _ _
                                                (@Tropic.spot_intro q6 q36 13 _ 23 rfl rfl) q8 _ (Tropic.spot_intro q6 q36 0 q8 23 rfl rfl) (And.left q4) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.rightMark q6 q39 _ q10 q40))
                                                (@Tropic.checked q6 q36 _ 23 rfl rfl)) :); have q199 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q155) q160 :); (Tropic.Mag.finish _ _ q199 :)
                                              exact Classical.byContradiction q200))

end Wise

end OAI.NumberTheory.RankCircuits.Frost

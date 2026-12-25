-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Steps
public import OAI.NumberTheory.RankCircuits.Flags.Cone
public import OAI.NumberTheory.RankCircuits.NSA.Select

/-!
# Rounding

A Pick selects one t per cell. Round flags by sampling cuts there.
Given a legal step objective on the line, there is a Pick minimizing the
objective on each cell; then rounding can only decrease that cost.

-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G}

namespace NSA.Grain

structure Pick (s : Grain G) where
  sample : s.cell → ℝˢ
  legal : Legal sample
  has (i) : s.Has i (sample i)

namespace Pick

variable {s : Grain G}

instance : Law s.Pick ((internalSpace Dyn.{0}).hom (internalSpace Dyn.{0})) :=
  Law.pull sample

instance : AllLegal s.Pick := ⟨fun p => p.legal⟩

theorem legal_mk : Legal (@Pick.mk G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Grain G), Plot (α := fun i => Grain G) (S := internalSpace Dyn) x → ∀ (x_1 : (i : Obj.El ↑I) → Obj.El (cell (x i)) → Obj.El (fixed ℝ)), Plot (α := fun i => Obj.El (cell (x i)) → Obj.El
    (fixed ℝ)) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn)) x_1 → ∀ (x_2 : ∀ (i : Obj.El ↑I), Legal (x_1 i)), Plot (α := fun i => Legal (x_1 i)) (S := trivialSpace Unit) x_2 → ∀ (x_3 : ∀ (i : Obj.El ↑I) (i_1 : Obj.El (cell
    (x i))), Has (x i) i_1 (x_1 i i_1)), Plot (α := fun i => ∀ (i_1 : Obj.El (cell (x i))), Has (x i) i_1 (x_1 i i_1)) (S := trivialSpace Unit) x_3 → Plot (α := fun i => Pick (x i)) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn))
    fun i => { sample := x_1 i, legal := x_2 i, has := x_3 i } from fun I => plot_fun (α := fun i => Grain G) (β := fun i x => (sample : Obj.El (cell x) → Obj.El (fixed ℝ)) → Legal sample → (∀ (i : Obj.El (cell x)), Has x i
    (sample i)) → Pick x) fun J r x a => plot_fun (α := fun i => Obj.El (cell (x i)) → Obj.El (fixed ℝ)) (β := fun i x_1 => Legal x_1 → (∀ (i_1 : Obj.El (cell (x i))), Has (x i) i_1 (x_1 i_1)) → Pick (x i)) fun J_1 r x_1 a_1 => plot_fun
    (α := fun i => Legal (x_1 i)) (β := fun i x_2 => (∀ (i_1 : Obj.El (cell (x (ieval r i)))), Has (x (ieval r i)) i_1 (x_1 i i_1)) → Pick (x (ieval r i))) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => ∀ (i_1 : Obj.El (cell (x (ieval r
    (ieval r_1 i))))), Has (x (ieval r (ieval r_1 i))) i_1 (x_1 (ieval r_1 i) i_1)) (β := fun i x_3 => Pick (x (ieval r (ieval r_1 i)))) fun J_3 r_2 x_3 a_3 => h J_3 (fun j => x (ieval r (ieval r_1 (ieval r_2 j)))) (Plot.reindex
    (α := fun j => Grain G) (Plot.reindex (α := fun j => Grain G) (Plot.reindex (α := fun i => Grain G) a r) r_1) r_2) (fun j => x_1 (ieval r_1 (ieval r_2 j))) (Plot.reindex (α := fun j => Obj.El (cell (x (ieval r (ieval r_1 j)))) → Obj.El
    (fixed ℝ)) (Plot.reindex (α := fun i => Obj.El (cell (x (ieval r i))) → Obj.El (fixed ℝ)) a_1 r_1) r_2) (fun j => x_2 (ieval r_2 j)) (Plot.reindex (α := fun i => Legal (α := Obj.El (cell (x (ieval r (ieval r_1 i)))) → Obj.El (fixed ℝ))
    (x_1 (ieval r_1 i))) a_2 r_2) x_3 a_3
  refine fun I s' hs f hf l hl h hh => (?_ : Plot (α := fun i => Pick (s' i)) (S := Space.hom (internalSpace Dyn) (internalSpace Dyn)) fun i => { sample := f i, legal := l i, has := h i }); exact hf

theorem legal_sample : Legal (@sample G) := by
  suffices h : ∀ (I : Probe) (x : Obj.El ↑I → Grain G), Plot x → ∀ (x_1 : (i : Obj.El ↑I) → Pick (x i)), Plot x_1 → Plot fun i => (x_1 i).sample from fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => h J_1 (fun j => x
    (ieval r j)) (Plot.reindex a r) x_1 a_1
  refine fun I s' hs f hf => (?_ : Plot fun i => (f i).sample); exact hf

variable (p : s.Pick)


open Classical in
def snap (t : ℝˢ) : ℝˢ :=
  if h : s.Inside t then p.sample (s.cellAt t h) else t

theorem legal_snap : Legal (@snap G) := by unfold snap; exact fun I => plot_fun (α := fun i => Grain G) (β := fun i x => Pick x → Obj.El (fixed ℝ) → Obj.El (fixed ℝ)) fun J r x a => plot_fun (α := fun i => Pick (x i)) (β := fun i x =>
                                             Obj.El (fixed ℝ) → Obj.El (fixed ℝ)) fun J_1 r x_1 a_1 => plot_fun (α := fun i => Obj.El (fixed ℝ)) (β := fun i x => Obj.El (fixed ℝ)) fun J_2 r_1 x_2 a_2 => @plot_dite _ (fun i => Obj.El
                                             (fixed ℝ)) _ _ (fun i => Inside (x (ieval r (ieval r_1 i))) (x_2 i)) (fun i => Classical.propDecidable (Inside (x (ieval r (ieval r_1 i))) (x_2 i))) _ _ (Plot.app (α := fun i => Prop)
                                             (β := fun i x => Prop) (f := fun i => And (lo (x (ieval r (ieval r_1 i))) < x_2 i)) (Plot.app (α := fun i => Prop) (β := fun i x => Prop → Prop) (f := fun x => And) (legal_and J_2) (x := fun i =>
                                             lo (x (ieval r (ieval r_1 i))) < x_2 i) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LT.lt (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ =>
                                             ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => low ρ.2)
                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (α := fun i => Grain G) (β := fun i x => Obj.El (HFinset (fixed ℝ))) (legal_points J_2)
                                             (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Grain G) (Plot.asLegal (α := fun i => Grain G) a J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J)
                                             (legal_ieval_const r J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2)))))))) a_2))) (x := fun i => x_2 i ≤ hi (x (ieval r
                                             (ieval r_1 i)))) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => LE.le (α := ℝ) ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_2) a_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ℝ) (fun ρ => high ρ.2)
                                             (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ) (legal_auto Transfer.Prog.empty J_2) (Plot.app (α := fun i => Grain G) (β := fun i x => Obj.El (HFinset (fixed ℝ))) (legal_points J_2)
                                             (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Grain G) (Plot.asLegal (α := fun i => Grain G) a J_2) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J)
                                             (legal_ieval_const r J_2) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_2) (plot_id J_2)))))))))) (plot_fun (α := fun i => Inside (x (ieval r
  (ieval r_1 i))) (x_2 i)) (β := fun i x => Obj.El (fixed ℝ)) fun J_3 r_2 x_3 a_3 => Plot.app (α := fun i => Obj.El (cell (x (ieval r (ieval r_1 (ieval r_2 i)))))) (β := fun i x => Obj.El (fixed ℝ)) (Plot.app (α := fun i => Pick (x (ieval r
  (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => Obj.El (cell (x (ieval r (ieval r_1 (ieval r_2 i))))) → Obj.El (fixed ℝ))
                                                      (Plot.app (α := fun i => Grain G) (β := fun i x => Pick x → Obj.El (cell x) → Obj.El (fixed ℝ)) (legal_sample J_3) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Grain G)
                                                        (Plot.asLegal (α := fun i => Grain G) a J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2)
                                                        (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                                        (α := fun i => Obj.El ↑J_1) (β := fun i x_4 => Pick (x (ieval r x_4))) (Plot.asLegal (α := fun i => Pick (x (ieval r i))) a_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_2)
                                                        (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3)
                                                        (plot_id J_3))))) (x := fun i => cellAt (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i)) (x_3 i)) (Plot.app (α := fun i => Inside (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i))) (β := fun i x_4 => Obj.El (cell (x (ieval r (ieval r_1 (ieval r_2 i)))))) (Plot.app (α := fun i => Obj.El (fixed ℝ)) (β := fun i x_4 => Inside (x (ieval r (ieval r_1 (ieval r_2 i)))) x_4 → Obj.El (cell (x (ieval r (ieval r_1 (ieval r_2 i)))))) (Plot.app (α := fun i => Grain G) (β := fun i x => (t : Obj.El (fixed ℝ)) → Inside x t → Obj.El (cell x)) (legal_cellAt J_3) (Plot.app (α := fun i => Obj.El ↑J) (β := fun i x => Grain G) (Plot.asLegal (α := fun i => Grain G) a J_3) (Plot.app (α := fun i => Obj.El ↑J_1) (β := fun i x => Obj.El ↑J) (legal_ieval_const r J_3) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El ↑J_1) (legal_ieval_const r_1 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El (fixed ℝ)) (Plot.asLegal (α := fun i => Obj.El (fixed ℝ)) a_2 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))) (x := fun i => x_3 i) (plot_proof (p := fun i => Inside (x (ieval r (ieval r_1 (ieval r_2 i)))) (x_2 (ieval r_2 i))) fun i => x_3 i))) (plot_fun (α := fun i => ¬Inside (x (ieval r (ieval r_1 i))) (x_2 i)) (β := fun i x => Obj.El (fixed ℝ)) fun J_3 r_2 x_3 a => Plot.app (α := fun i => Obj.El ↑J_2) (β := fun i x => Obj.El (fixed ℝ)) (Plot.asLegal (α := fun i => Obj.El (fixed ℝ)) a_2 J_3) (Plot.app (α := fun i => Obj.El ↑J_3) (β := fun i x => Obj.El ↑J_2) (legal_ieval_const r_2 J_3) (plot_id J_3)))

theorem snap_cell {t i} (h : s.Has i t) : p.snap t = p.sample i := by
  rw [snap,dif_pos h.inside,h.cellAt]

def Minimizes (f : ℝˢ → G.R) : Prop :=
  ∀ i t, s.Has i t → f (p.sample i) ≤ f t

theorem Minimizes.snap {p : s.Pick} {f} (m : p.Minimizes f) (t) :
    f (p.snap t) ≤ f t := by
  rw [Pick.snap]; split
  · exact m _ _ (has_cellAt _)
  · exact le_rfl

end Pick

def ends (s : Grain G) : s.Pick :=
  ⟨s.right,by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push
                ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (fixed ℝ)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) (HFinset.pred s.points)) J) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) × Subtype ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ↑ρ.2)
                (Transfer.Prog.plot_push ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (IPred (index s))
                (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (index s)) (cellPred s)) J) a))),s.has_right⟩

set_option maxRecDepth 100000 in
theorem legal_ends : Legal (@ends G) := by unfold ends; (set_option backward.isDefEq.respectTransparency false in
                                                                  let q6 := internalSpace Dyn
                                                                  let q12 := fixed ℝ
                                                                  have q15 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                  let q16 := Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty q12
                                                                  let q23 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                  let q34 := fun (ρ : Sigma q23) => Subtype ρ.2
                                                                  have q84 := fun (q66 : Grain G) (q67 : Probe) => have q82 := (fun (q68 : Probe) (q69 : Obj.El (Arr q68.obj q67.obj)) (q70 : Obj.El q68.obj → Obj.El (cell q66))
                                                                    (q71 : Plot q70) => have q74 := (fun (q72 : Obj.El q68.obj) => @ival._proof_1 q12 (HFinset.pred q66.points) (ival (q70 q72)) :); have q75 := (@legal_auto _ _ _
                                                                    (instAllLegalEl (fixed (Option (Sigma q23)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q23 (IPred q12) q16 (HFinset.pred q66.points)) q68 :); have q78 := (fun
                                                                    (q76 : Obj.El q68.obj) => @ival._proof_1 (index q66) (cellPred q66) (q70 q76) :); have q79 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q23))))
                                                                    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q23 (IPred (index q66)) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty
                                                                    (index q66)) (cellPred q66)) q68 :); have q80 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (cellPred q66)) _ _ q79 q71 :);
                                                                    have q81 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (HFinset.pred q66.points)) _ (fun i => ival (q70 i)) q75 (@Transfer.Prog.plot_read _ _ _ _ _ _ q78 q80) :);
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q74 q81 :) :); (@plot_fun q67 (fun i => Obj.El (cell q66)) (fun i x => Obj.El q12) q6 q6 (fun i => instLawElInternalSpaceDyn
                                                                                                                            (cell q66)) (fun i x => instLawElInternalSpaceDyn q12) (fun i i_1 => weight q66 (ival i_1)) q82 :)
                                                                  have q85 := @has_right G
                                                                  exact fun (q1 : Probe) => have q65 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Grain G) (q5 : Plot q4) => have q37 := (fun (q7 : Probe)
                                                                    (q8 : Obj.El (Arr q7.obj q2.obj)) (q9 : (j : Obj.El q7.obj) → Obj.El (cell (q4 (ieval q8 j)))) (q10 : Plot q9) => have q14 := (fun (q11 : Obj.El q7.obj) =>
                                                                    @ival._proof_1 q12 (HFinset.pred (q4 (ieval q8 q11)).points) (ival (q9 q11)) :); have q19 := (fun (q17 : Obj.El q7.obj) => @HFinset.pred._proof_1 q12 ((q4
                                                                    (ieval q8 q17)).points) :); have q20 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q7) (plot_id q7) :); have q21 := (Plot.app (@legal_points G q7) (Plot.app
                                                                    (Plot.asLegal q5 q7) q20) :); have q22 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) (@legal_auto _ _ _ q15 q16 q7) q21 :);
                                                                    have q24 := (@Transfer.Prog.plot_push _ _ q23 _ _ (fun i => HFinset.pred (q4 (ieval q8 i)).points) (@legal_auto _ _ _ q15 q16 q7)
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q19 q22) :); have q27 := (fun (q25 : Obj.El q7.obj) => @ival._proof_1 (index (q4 (ieval q8 q25))) (cellPred (q4 (ieval q8 q25)))
                                                                    (q9 q25) :); have q28 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q7 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _
                                                                    (fun i => index (q4 (ieval q8 i))) q28 (@Transfer.Prog.plot_readType q7 _ _ _ q24) :); have q31 := (fun (q30 : Obj.El q7.obj) => @cellPred._proof_1 G (q4
                                                                    (ieval q8 q30)) :); have q32 := (Transfer.Prog.plot_push _ (fun ρ => Finset ℝ) q28 q21 :); have q33 := (@Transfer.Prog.plot_push _ _ q23 _ _ (fun i => cellPred (q4
                                                                    (ieval q8 i))) q29 (@Transfer.Prog.plot_read _ _ _ _ _ _ q31 q32) :); have q35 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (cellPred (q4
                                                                    (ieval q8 i)))) _ _ q33 q10 :); have q36 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (HFinset.pred (q4 (ieval q8 i)).points)) _ (fun i => ival (q9 i)) q24
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q35) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q14 q36 :) :); have q38 := (@plot_fun q2 (fun i => Obj.El (cell (q4 i)))
                                                                    (fun i x => Obj.El q12) q6 q6 (fun i => instLawElInternalSpaceDyn (cell (q4 i))) (fun i x => instLawElInternalSpaceDyn q12) (fun i i_1 => weight (q4 i) (ival i_1)) q37 :);
                                                                    have q39 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Pick.legal_mk G q2) q5) (fun i => right (q4 i)) q38 :);
                                                                    have q60 : (∀ (q40 : Obj.El q2.obj) (q41 : Probe), Plot fun (i : Obj.El q41.obj) (i_1 : Obj.El (cell (q4 q40))) => weight (q4 q40) (ival i_1)) := (fun
                                                                    (q40 : Obj.El q2.obj) => let q45 := (cell (q4 q40) :); (fun (q41 : Probe) => have q57 := (fun (q42 : Probe) (q43 : Obj.El (Arr q42.obj q41.obj))
                                                                    (q44 : Obj.El q42.obj → Obj.El q45) (q46 : Plot q44) => have q49 := (fun (q47 : Obj.El q42.obj) => @ival._proof_1 q12 (HFinset.pred (q4 q40).points) (ival (q44 q47)) :);
                                                                    have q50 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option (Sigma q23)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q23 (IPred q12) q16 (HFinset.pred
                                                                    (q4 q40).points)) q42 :); have q53 := (fun (q51 : Obj.El q42.obj) => @ival._proof_1 (index (q4 q40)) (cellPred (q4 q40)) (q44 q51) :); have q54 := (@legal_auto _ _ _
                                                                    (instAllLegalEl (fixed (Option (Sigma q23)))) (Transfer.Prog.push ((_ : PUnit.{1}) × Type) q23 (IPred (index (q4 q40))) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
                                                                    (GermKit.U.standard Type) Transfer.Prog.empty (index (q4 q40))) (cellPred (q4 q40))) q42 :); have q55 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (cellPred
                                                                    (q4 q40))) _ _ q54 q46 :); have q56 := (@Transfer.Prog.plot_push _ _ q34 (fun i => ISub (HFinset.pred (q4 q40).points)) _ (fun i => ival (q44 i)) q50
                                                                    (@Transfer.Prog.plot_read _ _ _ _ _ _ q53 q55) :); (@Transfer.Prog.plot_read _ _ _ _ _ _ q49 q56 :) :); (@plot_fun q41 (fun i => Obj.El q45) (fun i x => Obj.El q12) q6 q6
                                                                    (fun i => instLawElInternalSpaceDyn q45) (fun i x => instLawElInternalSpaceDyn q12) (fun i i_1 => weight (q4 q40) (ival i_1)) q57 :) :) :); have q61 := (@plot_proof _
                                                                    (fun i => Legal (right (q4 i))) q60 :); have q63 := (fun (q62 : Obj.El q2.obj) => @has_right G (q4 q62) :); (@Plot.app _ _ _ _ _ _ _ _
                                                                    (@Plot.app _ _ _ _ _ _ _ _ q39 q60 q61) q63 (@plot_proof q2 _ q63) :) :);
                                                                    (@plot_fun q1 (fun i => Grain G) (fun i => Pick) q6 (Space.hom q6 q6) (fun i => instLawInternalSpaceDyn) (fun i => @Pick.instLawHomInternalSpaceDyn G) (fun i s =>
                                                                       { sample := right s, legal := q84 s, has := q85 s }) q65 :))

instance {s : Grain G} : Inhabited s.Pick := ⟨s.ends⟩

universe u

/-- Legal selection of cell-wise minimizers. -/
theorem choose_pick {I : Obj.{u}} [Testable I] (s : I → Grain G) (f : I → ℝˢ → G.R)
    (u : I → Grain G) (sub : ∀ i, s i ⊆ u i)
    (hs : ∀ i t, (s i).Inside t → t ≤ (u i).hi → f i ((u i).ceil t) = f i t)
    (ls : Legal s) (lu : Legal u) (lf : Legal f) :
    ∃ p : ∀ i, (s i).Pick, Legal p ∧ ∀ i, (p i).Minimizes (f i) := by
  classical
  let P (i : I) (j : (s i).cell) (t : ℝˢ) :=
    (s i).Has j t ∧ ∀ a, (s i).Has j a → f i t ≤ f i a
  have ex : ∃ t : ∀ i, (s i).cell → ℝˢ, Legal t ∧ ∀ i j, P i j (t i j) := by
    refine select2 (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop)
      (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Type) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type)
      (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop)
      (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J) (Plot.app
      (legal_points J) (Plot.app (ls J) a))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Finset ℝ) (fun ρ => ↥ρ.2 → Prop) (fun ρ i => low ρ.2 < (fun x => ↑x) i) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Finset ℝ)
      (legal_auto Transfer.Prog.empty J) (Plot.app (legal_points J) (Plot.app (ls J) a)))))) P ?_
    intro K _ i li j lj
    let g (k : K) (a) :=
      if (s (i k)).Has (j k) a then a else (s (i k)).right (j k)
    obtain ⟨b,lb,r⟩ := Legal.choose_min
      (f := fun k a => f (i k) (g k ((u (i k)).weight a))) (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q24 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                                let q31 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                                exact fun (q1 : Probe) => have q61 := (fun (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El K) (q5 : Plot q4) =>
                                                                  have q59 : (∀ (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj)) (q8 : (j : Obj.El q6.obj) → Obj.El (index (u (i (q4 (ieval q7 j)))))), Plot q8 → Plot fun i_1 => f (i (q4
                                                                    (ieval q7 i_1))) (if Has (s (i (q4 (ieval q7 i_1)))) (j (q4 (ieval q7 i_1))) (weight (u (i (q4 (ieval q7 i_1)))) (q8 i_1)) then (fun i_2 => weight (u (i (q4
                                                                    (ieval q7 i_2)))) (q8 i_2)) i_1 else (fun i_2 => right (s (i (q4 (ieval q7 i_2)))) (j (q4 (ieval q7 i_2)))) i_1)) := (fun (q6 : Probe) (q7 : Obj.El (Arr q6.obj q2.obj))
                                                                  (q8 : (j : Obj.El q6.obj) → Obj.El (index (u (i (q4 (ieval q7 j)))))) (q9 : Plot q8) => have q10 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q6) (plot_id q6) :);
                                                                  have q11 := (Plot.app (li q6) (Plot.app (Plot.asLegal q5 q6) q10) :); have q12 := (@legal_auto _ _ _ (instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty q6 :);
                                                                  have q15 := (fun (q13 : Obj.El q6.obj) => @left._proof_1 G (s (i (q4 (ieval q7 q13)))) (j (q4 (ieval q7 q13))) :); have q16 := (Plot.app (@legal_points G q6) (Plot.app
                                                                  (ls q6) q11) :); have q17 := (Transfer.Prog.plot_push _ (fun ρ => Finset ℝ) q12 q16 :); have q18 := (Plot.app (lj q6) (Plot.app (Plot.asLegal q5 q6) q10) :);
                                                                  have q19 := (Transfer.Prog.plot_push _ (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) => { i : ↥ρ.2 // low ρ.2 < i.val }) q17 q18 :); have q20 := (@Transfer.Prog.plot_push _ _
                                                                  (fun ρ => ℝ) _ _ (fun i_1 => left (s (i (q4 (ieval q7 i_1)))) (j (q4 (ieval q7 i_1)))) q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q19) :); have q23 := (fun
                                                                  (q21 : Obj.El q6.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred (u (i (q4 (ieval q7 q21)))).points) (q8 q21) :); have q25 := (@legal_auto _ _ _ q24
                                                                  (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) q6 :); have q28 := (fun (q26 : Obj.El q6.obj) => @HFinset.pred._proof_1
                                                                  (fixed ℝ) ((u (i (q4 (ieval q7 q26)))).points) :); have q29 := (Plot.app (@legal_points G q6) (Plot.app (lu q6) q11) :); have q30 := (Transfer.Prog.plot_push _ (fun ρ =>
                                                                  Finset ρ.2) q25 q29 :); have q32 := (@Transfer.Prog.plot_push _ _ q31 _ _ (fun i_1 => HFinset.pred (u (i (q4 (ieval q7 i_1)))).points) q25
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q28 q30) :); have q33 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (HFinset.pred (u (i (q4
                                                                  (ieval q7 i_1)))).points)) _ _ q32 q9 :); let q34 := (fun i_1 => weight (u (i (q4 (ieval q7 i_1)))) (q8 i_1) :); have q35 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                  ℝ) _ _ q34 q20 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q33) :); have q36 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q35 :);
                                                                  have q37 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ q34 q12 (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q33) :); have q40 := (fun (q38 : Obj.El q6.obj) => @ival._proof_1
                                                                  (fixed ℝ) (HFinset.pred (s (i (q4 (ieval q7 q38)))).points) (ival (j (q4 (ieval q7 q38)))) :); have q43 := (fun (q41 : Obj.El q6.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s
                                                                  (i (q4 (ieval q7 q41)))).points) :); have q44 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 (@Transfer.Prog.plot_push q6 _ _ _ _ _ q25 q16) :);
                                                                  have q45 := (@Transfer.Prog.plot_push _ _ q31 _ _ (fun i_1 => HFinset.pred (s (i (q4 (ieval q7 i_1)))).points) q25 q44 :); have q48 := (fun (q46 : Obj.El q6.obj) =>
                                                                  @ival._proof_1 (index (s (i (q4 (ieval q7 q46))))) (cellPred (s (i (q4 (ieval q7 q46))))) (j (q4 (ieval q7 q46))) :); have q49 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                                  Type) _ _ (fun i_1 => index (s (i (q4 (ieval q7 i_1))))) q12 (@Transfer.Prog.plot_readType q6 _ _ _ q45) :); have q51 := (fun (q50 : Obj.El q6.obj) => @cellPred._proof_1 G (s
                                                                  (i (q4 (ieval q7 q50)))) :); have q52 := (@Transfer.Prog.plot_push _ _ q31 _ _ (fun i_1 => cellPred (s (i (q4 (ieval q7 i_1))))) q49
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q51 q17) :); have q53 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (cellPred (s (i (q4
                                                                  (ieval q7 i_1)))))) _ _ q52 q18 :); have q54 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (HFinset.pred (s (i (q4 (ieval q7 i_1)))).points)) _
                                                                  (fun i_1 => ival (j (q4 (ieval q7 i_1)))) q45 (@Transfer.Prog.plot_read _ _ _ _ _ _ q48 q53) :); let q55 := (fun i_1 => right (s (i (q4 (ieval q7 i_1)))) (j (q4
                                                                  (ieval q7 i_1))) :); have q56 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ q55 q37 (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q54) :);
                                                                  have q57 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q56 :); have q58 := (@plot_ite _ _ _ _ (fun i_1 => Has (s (i (q4 (ieval q7 i_1)))) (j (q4 (ieval q7 i_1)))
                                                                  (weight (u (i (q4 (ieval q7 i_1)))) (q8 i_1))) (fun i_1 => Classical.propDecidable (Has (s (i (q4 (ieval q7 i_1)))) (j (q4 (ieval q7 i_1))) (weight (u (i (q4
                                                                  (ieval q7 i_1)))) (q8 i_1)))) q34 q55 (Plot.app (Plot.app (legal_and q6) q36) q57) (@Transfer.Prog.plot_read _ _ _ _ _ _ q23 q33)
                                                                  (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q54) :); (Plot.app (Plot.app (lf q6) q11) q58 :) :); (@plot_fun q2 (fun i_1 => Obj.El (index (u (i (q4 i_1))))) (fun i_1 x =>
                                                                  Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i_1 => instLawElInternalSpaceDyn (index (u (i (q4 i_1))))) (fun i_1 x =>
                                                                  Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 a => f (i (q4 i_1)) (g (q4 i_1) (weight (u (i (q4 i_1))) a))) q59 :) :);
                                                                  (@plot_fun q1 (fun i => Obj.El K) (fun i_1 x => Obj.El (index (u (i x))) → Scale.R G) (internalSpace Dyn) (Space.hom (internalSpace Dyn) (Space.witness (internalSpace Dyn)))
                                                                     (fun i => instLawElInternalSpaceDyn K) (fun i_1 x => instLawForallHom) (fun i_1 k a => f (i k) (g k (weight (u
                                                                     (i k)) a))) q61 :))) (by exact fun I_1 => plot_fun fun J r x a => Transfer.Prog.plot_readType ((ρ : (_ : PUnit.{1}) × Type) × (ρ.2 → Prop)) (fun ρ => Subtype ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => ρ.2 → Prop) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J) (Transfer.Prog.plot_read ((ρ : (_ : PUnit.{1}) × Type) × Finset ρ.2) (fun ρ => ρ.1.2 → Prop) (fun ρ i => i ∈ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Type) (fun ρ => Finset ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) J) (Plot.app (legal_points J) (Plot.app (lu J) (Plot.app (li J) a)))))))
    refine ⟨fun k => g k ((u (i k)).weight (b k)), by (set_option backward.isDefEq.respectTransparency false in
                                                       have q16 := instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × Type)))
                                                       let q23 := fun (ρ : (_ : PUnit.{1}) × Type) => ρ.2 → Prop
                                                       exact fun (q1 : Probe) => have q50 : (∀ (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El K), Plot q4 → Plot fun i_1 => if Has (s (i (q4 i_1))) (j (q4 i_1))
                                                                                   (weight (u (i (q4 i_1))) (b (q4 i_1))) then (fun i_2 => weight (u (i (q4 i_2))) (b (q4 i_2))) i_1 else right (s (i (q4 i_1))) (j (q4 i_1))) := (fun
                                                         (q2 : Probe) (q3 : Obj.El (Arr q2.obj q1.obj)) (q4 : Obj.El q2.obj → Obj.El K) (q5 : Plot q4) => have q6 := (@legal_auto _ _ _ (instAllLegalEl (fixed
                                                         (Option Unit))) Transfer.Prog.empty q2 :); have q8 := (fun (q7 : Obj.El q2.obj) => @left._proof_1 G (s (i (q4 q7))) (j (q4 q7)) :); have q9 := (Plot.app (@legal_points G q2) (Plot.app
                                                         (ls q2) (Plot.app (li q2) q5)) :); have q10 := (Transfer.Prog.plot_push _ (fun ρ => Finset ℝ) q6 q9 :); have q11 := (Transfer.Prog.plot_push _ (fun (ρ : (_ : PUnit.{1}) × Finset ℝ) =>
                                                         { i : ↥ρ.2 // low ρ.2 < i.val }) q10 (Plot.app (lj q2) q5) :); have q12 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i_1 => left (s (i (q4 i_1))) (j (q4 i_1))) q6
                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q8 q11) :); have q15 := (fun (q13 : Obj.El q2.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred (u (i (q4 q13))).points) (b (q4 q13)) :);
                                                         have q17 := (@legal_auto _ _ _ q16 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty (fixed ℝ)) q2 :); have q20 := (fun
                                                         (q18 : Obj.El q2.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((u (i (q4 q18))).points) :); have q21 := (Plot.app (@legal_points G q2) (Plot.app (lu q2) (Plot.app (li q2) q5)) :);
                                                         have q22 := (Transfer.Prog.plot_push _ (fun ρ => Finset ρ.2) q17 q21 :); have q24 := (@Transfer.Prog.plot_push _ _ q23 _ _ (fun i_1 => HFinset.pred (u (i (q4 i_1))).points) q17
                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q20 q22) :); have q25 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (HFinset.pred (u (i (q4 i_1))).points)) _ _ q24
                                                         (Plot.app (lb q2) q5) :); let q26 := (fun i_1 => weight (u (i (q4 i_1))) (b (q4 i_1)) :); have q27 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ q26 q12
                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q25) :); have q28 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 < ρ.2) q27 :); have q29 := (@Transfer.Prog.plot_push _ _ (fun ρ =>
                                                         ℝ) _ _ q26 q6 (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q25) :); have q32 := (fun (q30 : Obj.El q2.obj) => @ival._proof_1 (fixed ℝ) (HFinset.pred (s (i (q4 q30))).points) (ival (j
                                                         (q4 q30))) :); have q35 := (fun (q33 : Obj.El q2.obj) => @HFinset.pred._proof_1 (fixed ℝ) ((s (i (q4 q33))).points) :); have q36 := (@Transfer.Prog.plot_read _ _ _ _ _ _ q35
                                                         (@Transfer.Prog.plot_push q2 _ _ _ _ _ q17 q9) :); have q37 := (@Transfer.Prog.plot_push _ _ q23 _ _ (fun i_1 => HFinset.pred (s (i (q4 i_1))).points) q17 q36 :); have q40 := (fun
                                                         (q38 : Obj.El q2.obj) => @ival._proof_1 (index (s (i (q4 q38)))) (cellPred (s (i (q4 q38)))) (j (q4 q38)) :); have q41 := (@Transfer.Prog.plot_push _ _ (fun ρ => Type) _ _ (fun i_1 =>
                                                         index (s (i (q4 i_1)))) q6 (@Transfer.Prog.plot_readType q2 _ _ _ q37) :); have q43 := (fun (q42 : Obj.El q2.obj) => @cellPred._proof_1 G (s (i (q4 q42))) :);
                                                         have q44 := (@Transfer.Prog.plot_push _ _ q23 _ _ (fun i_1 => cellPred (s (i (q4 i_1)))) q41 (@Transfer.Prog.plot_read _ _ _ _ _ _ q43 q10) :);
                                                         have q45 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (cellPred (s (i (q4 i_1))))) _ _ q44 (Plot.app (lj q2) q5) :);
                                                         have q46 := (@Transfer.Prog.plot_push _ _ (fun ρ => Subtype ρ.2) (fun i_1 => ISub (HFinset.pred (s (i (q4 i_1))).points)) _ (fun i_1 => ival (j (q4 i_1))) q37
                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q40 q45) :); have q47 := (@Transfer.Prog.plot_push _ _ (fun ρ => ℝ) _ _ (fun i_1 => right (s (i (q4 i_1))) (j (q4 i_1))) q29
                                                         (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q46) :); have q48 := (Transfer.Prog.plot_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) q47 :); (@plot_ite _ _ _ _ (fun i_1 => Has (s (i (q4 i_1))) (j
                                                         (q4 i_1)) (weight (u (i (q4 i_1))) (b (q4 i_1)))) (fun i_1 => Classical.propDecidable (Has (s (i (q4 i_1))) (j (q4 i_1)) (weight (u (i (q4 i_1))) (b (q4 i_1))))) q26 (fun i_1 => right
                                                         (s (i (q4 i_1))) (j (q4 i_1))) (Plot.app (Plot.app (legal_and q2) q28) q48) (@Transfer.Prog.plot_read _ _ _ _ _ _ q15 q25) (@Transfer.Prog.plot_read _ _ _ _ _ _ q32 q46) :) :);
                                                         (@plot_fun q1 (fun i => Obj.El K) (fun i x => Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn K) (fun i x => instLawElInternalSpaceDyn
                                                            (fixed ℝ)) (fun i_1 k => g k (weight (u (i k)) (b k))) q50 :)), fun k => ⟨?_,fun a h => ?_⟩⟩
    · dsimp only [g]; split
      · assumption
      · exact has_right ..
    · have m := sub _ ((s (i k)).right_mem (j k))
      have ah := h.2.trans (le_hi m)
      obtain ⟨w,e⟩ := exists_weight_eq (ceil_mem ah)
      have gw : g k ((u (i k)).weight w) = (u (i k)).ceil a := by
        rw [e]
        exact if_pos ⟨h.1.trans_le (le_ceil ah),ceil_le m h.2⟩
      exact (r k w).trans_eq (by rw [gw,hs _ _ h.inside ah])
  obtain ⟨t,_,r⟩ := ex
  exact ⟨fun i => ⟨t i, by exact fun I_1 => Plot.app (‹Legal t› I_1) (legal_auto i I_1), fun j => (r i j).1⟩, by exact fun I_1 => plot_fun fun J r_1 x a => Plot.app (Plot.app (Plot.app (Plot.app (Pick.legal_mk J) (Plot.app (ls J) a))
                                                                                                                   (Plot.app (‹Legal t› J) a)) (plot_proof fun i I_2 => Plot.app (‹Legal t› I_2) (legal_auto (x i) I_2))) (plot_proof fun i j =>
                                                                                                                   (r (x i) j).left), fun i j => (r i j).2⟩

theorem exists_pick (s : Grain G) (f : ℝˢ → G.R)
    (u : Grain G) (sub : s ⊆ u)
    (hs : ∀ t, s.Inside t → t ≤ u.hi → f (u.ceil t) = f t)
    (lf : Legal f) :
    ∃ p : s.Pick, p.Minimizes f :=
  let ⟨p,_,m⟩ := choose_pick (ls := by exact fun I => plot_fun fun J r x a => legal_auto s J) (lu := by exact fun I => plot_fun fun J r x a => legal_auto u J) (lf := by exact fun I => plot_fun fun J r x a => lf J) (fun _ : s.index => s)
    (fun _ => f)
    (fun _ => u) (fun _ => sub) (fun _ => hs)
  ⟨p Classical.ofNonempty,m _⟩

theorem exists_pick_cut {C : HX G κ} {V : C.Obj} (s : Grain G) (X : V.Flag) (f : V.Sub → G.R)
    (lf : Legal f) :
    ∃ p : s.Pick, p.Minimizes (fun t => f (X.cut t)) :=
  let ⟨r,h⟩ := X.grain
  exists_pick (lf := by exact fun I => plot_fun fun J r x a => Plot.app (lf J) (Plot.app (Plot.app (Plot.app (HX.Obj.Flag.legal_cut J) (legal_auto V J)) (legal_auto X J)) a)) s _ (s ∪ r) subset_union_left
    (fun _ _ ht => congrArg f ((h.mono subset_union_right).ceil ht))

/-- Upper bound on the mesh. -/
def Fine (s : Grain G) (d : ℝˢ) : Prop :=
  0 ≤ d ∧ ∀ i, s.width i ≤ d

theorem Pick.snap_bounds {s : Grain G} (p : s.Pick) {d} (h : s.Fine d) (t) :
    t-d ≤ p.snap t ∧ p.snap t ≤ t+d := by
  rw [snap]; split
  · next e => (set_option backward.isDefEq.respectTransparency false in
               let q2 := p.sample (cellAt s t e)
               have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
               let q4 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
               let q5 := Tropic.Op.sub q4 (t - d) q2
               let q6 := left s (cellAt s t e)
               let q7 := Tropic.Op.sub q4 q2 (t + d)
               let q8 : (Tropic.Basis q4) := { base := 23, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => t - d) (Tropic.fork q4 1 (fun h => d) fun h => t)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q5) fun h =>
                                                 q2) (Tropic.fork q4 5 (fun h => right s (cellAt s t e) - q6) fun h => q6))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => right s (cellAt s t e)) fun h => Tropic.Op.sub q4
                 (right s (cellAt s t e) - q6) d) (Tropic.fork q4 9 (fun h => Tropic.Op.sub q4 t (right s (cellAt s t e))) fun h => Tropic.Op.sub q4 q2 q6)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => t + d) fun h => q7)
                 (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 t q6) fun h => Tropic.Op.sub q4 q2 (right s (cellAt s t e))))) }
               have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 3 q5 23 rfl rfl) _ _ (Tropic.spot_intro q4 q8 4 q2 23 rfl rfl) _ _ (Tropic.spot_intro q4 q8 0 (t - d) 23 rfl rfl) (Tropic.Op.subRow q4 (t - d) q2)
               have q10 := Tropic.spot_intro q4 q8 7 (right s (cellAt s t e)) 23 rfl rfl
               have q11 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q4 q8 5 _ 23 rfl rfl) _ _ (Tropic.spot_intro q4 q8 6 q6 23 rfl rfl) _ _ q10 (Tropic.Op.subRow q4 (right s (cellAt s t e)) q6)
               have q12 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q9) _ q11
               have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q8 0 (t - d) 23 rfl rfl) _ _ (Tropic.spot_intro q4 q8 1 d 23 rfl rfl) _ _ (Tropic.spot_intro q4 q8 2 t 23 rfl rfl) (Tropic.Op.subRow q4 t d)
               have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q12
               have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 9 _ 23 rfl rfl) _ _ q10 t _ (Tropic.spot_intro q4 q8 2 t 23 rfl rfl) (@Tropic.Op.subRow q4 t _)) _ (@Tropic.Lin.rzNeg q4 q8 _
                 (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 10 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q8 6 q6 23 rfl rfl) q2 _ (Tropic.spot_intro q4 q8 4 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 q6)))
               have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 8 _ 23 rfl rfl) d _ (Tropic.spot_intro q4 q8 1 d 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 5 _ 23 rfl rfl)
                 (@Tropic.Op.subRow q4 _ d)) _ q15
               have q17 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q16)
               have q18 := Tropic.spot_intro q4 q8 8 (Tropic.Op.sub q4 (right s (cellAt s t e) - q6) d) 23 rfl rfl
               have q19 := @Iff.mp (width s (cellAt s t e) ≤ d) (Tropic.Good q4 true true (Tropic.Op.sub q4 (right s (cellAt s t e) - q6) d)) (@Tropic.Op.leSub q4 _ d) (And.right h (cellAt s t e))
               have q20 := Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q19)
               have q21 := Tropic.spot_intro q4 q8 9 (Tropic.Op.sub q4 t (right s (cellAt s t e))) 23 rfl rfl
               have q22 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 t (right s (cellAt s t e)))) (Tropic.Op.leSub q4 t (right s (cellAt s t e))) (And.right (has_cellAt e))
               have q25 := fun (q23 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 q2 q6)) => Iff.mp (Tropic.Op.ltNot q4 q6 q2) (@And.left _ _ (@has G s p _)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 q2 q6) (@Tropic.Step.sign_cover q4 _ q23))
               have q26 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@Tropic.spot_intro q4 q8 10 _ 23 rfl rfl) (Classical.byContradiction q25)
               have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q21 q22) (Tropic.Pack.spot (Nat.pow 23 10)) q26
               have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 q7 _ (Tropic.spot_intro q4 q8 12 q7 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 11 _ 23 rfl rfl) q2 _
                 (Tropic.spot_intro q4 q8 4 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 _))) _ q11
               have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 t _ (Tropic.spot_intro q4 q8 2 t 23 rfl rfl) d _ (Tropic.spot_intro q4 q8 1 d 23 rfl rfl) _ _
                 (@Tropic.spot_intro q4 q8 11 _ 23 rfl rfl) rfl)) _ q30
               have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q4 q8 _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 13 _ 23 rfl rfl) q6 _ (Tropic.spot_intro q4 q8 6 q6 23 rfl rfl) t _ (Tropic.spot_intro q4 q8 2 t 23 rfl rfl)
                 (@Tropic.Op.subRow q4 t q6))) _ (@Tropic.Lin.radd q4 q8 _ _ (@Tropic.spot_intro q4 q8 14 _ 23 rfl rfl) _ _ q10 q2 _ (Tropic.spot_intro q4 q8 4 q2 23 rfl rfl) (@Tropic.Op.subRow q4 q2 _))
               have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q8 _ _ q18 d _ (Tropic.spot_intro q4 q8 1 d 23 rfl rfl) _ _ (@Tropic.spot_intro q4 q8 5 _ 23 rfl rfl) (@Tropic.Op.subRow q4 _ d)) _ q32
               have q34 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33)
               have q35 := Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (@Tropic.Lin.ofGood q4 q8 _ q7 _ _ _ q18 q19)
               have q38 := fun (q36 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 t q6)) => Iff.mp (Tropic.Op.ltNot q4 q6 t) (And.left (has_cellAt e)) (@Iff.mpr _ _ (@Tropic.Op.leSub q4 t q6) (@Tropic.Step.sign_cover q4 _ q36))
               have q39 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (@Tropic.spot_intro q4 q8 13 _ 23 rfl rfl) (Classical.byContradiction q38)
               have q40 := Tropic.spot_intro q4 q8 14 (Tropic.Op.sub q4 q2 (right s (cellAt s t e))) 23 rfl rfl
               have q41 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 q2 (right s (cellAt s t e)))) (Tropic.Op.leSub q4 q2 (right s (cellAt s t e))) (@And.right _ _ (@has G s p _))
               have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 13)) q39 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q40 q41)
               have q44 := fun (q29 : ¬Tropic.Good q4 true true q7) => Tropic.Lin.finish q4 q8 true q7 true (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.spot_intro q4 q8 12 q7 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 11))))) (Tropic.Pack.plus
                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                 (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.spot
                 (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 14)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 23 4))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q42) 0
                 (@Tropic.checked q4 q8 _ 23 rfl rfl) q29
               have q45 := @Iff.mpr _ (Tropic.Good q4 true true q7) (Tropic.Op.leSub q4 q2 (t + d)) (Classical.byContradiction q44)
               have q49 := fun (q1 : ¬(t - d ≤ q2 ∧ q2 ≤ t + d)) => have q47 := (fun (q28 : Tropic.Good q4 true true q5) => have q46 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ q2) q28) q45 :); (q1 q46 :) :);
                 (Tropic.Lin.finish q4 q8 true q5 true (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro _ _ 3 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot
                    (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                    (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))
                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                    (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q27) 0 (@Tropic.checked q4 q8 _ 23 rfl rfl) q47 :)
               exact Classical.byContradiction q49)
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q3 : Tropic.Kit := { K := Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
     let q4 := Tropic.Op.sub q3 t (t + d)
     let q5 := Tropic.Op.sub q3 (t - d) t
     let q6 : (Tropic.Basis q3) := { base := 9, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => t) (Tropic.fork q3 1 (fun h => d) fun h => t + d)) (Tropic.fork q3 3 (fun h => q4) (Tropic.fork q3 4 (fun h => t - d) fun h => q5)) }
     have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 0 t 9 rfl rfl) _ _ (Tropic.spot_intro q3 q6 1 d 9 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 (t + d) 9 rfl rfl) (@Eq.refl (Obj.El (fixed ℝ)) (t + d))
     have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q6 3 q4 9 rfl rfl) _ _ (Tropic.spot_intro q3 q6 2 (t + d) 9 rfl rfl) _ _ (Tropic.spot_intro q3 q6 0 t 9 rfl rfl) (Tropic.Op.subRow q3 t (t + d))
     have q9 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q7) _ (Tropic.Lin.rzNeg _ _ _ q8)
     have q10 := Tropic.Lin.ofGood _ _ true q4 false _ _ (Tropic.spot_intro q3 q6 1 d 9 rfl rfl) (And.left h)
     have q11 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q9) (Tropic.Pack.spot (Nat.pow 9 1)) q10
     have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 _ _ (@Tropic.spot_intro q3 q6 4 _ 9 rfl rfl) d _ (Tropic.spot_intro q3 q6 1 d 9 rfl rfl) t _ (Tropic.spot_intro q3 q6 0 t 9 rfl rfl)
       (@Tropic.Op.subRow q3 t d))) _ (@Tropic.Lin.rzNeg q3 q6 _ (@Tropic.Lin.radd q3 q6 q5 _ (Tropic.spot_intro q3 q6 5 q5 9 rfl rfl) t _ (Tropic.spot_intro q3 q6 0 t 9 rfl rfl) _ _ (@Tropic.spot_intro q3 q6 4 _ 9 rfl rfl)
       (@Tropic.Op.subRow q3 _ t)))
     have q15 := Tropic.Lin.ofGood _ _ true q5 false _ _ (Tropic.spot_intro q3 q6 1 d 9 rfl rfl) (And.left h)
     have q16 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q14) (Tropic.Pack.spot (Nat.pow 9 1)) q15
     have q18 := fun (q13 : ¬Tropic.Good q3 true true q5) => Tropic.Lin.finish q3 q6 true q5 true (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.spot_intro q3 q6 5 q5 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4)))))) (Tropic.Pack.spot (Nat.pow 9 1))) q16 0 (@Tropic.checked q3 q6 _ 9 rfl rfl) q13
     have q19 := @Iff.mpr _ (Tropic.Good q3 true true q5) (Tropic.Op.leSub q3 (t - d) t) (Classical.byContradiction q18)
     have q23 := fun (q1 : ¬(t - d ≤ t ∧ t ≤ t + d)) => have q21 := (fun (q12 : Tropic.Good q3 true true q4) => have q20 := (And.intro q19 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 t _) q12) :); (q1 q20 :) :);
       (Tropic.Lin.finish q3 q6 true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
          (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 9 0)))))) (Tropic.Pack.spot (Nat.pow 9 1))) q11 0 (@Tropic.checked q3 q6 _ 9 rfl rfl) q21 :)
     exact Classical.byContradiction q23)

end NSA.Grain

namespace HX.Obj.Flag
variable {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {s : Grain G} (X : V.Flag) (p : s.Pick)

/-- Round by selecting a level in each cell. Clips scores to [lo,hi]. -/
def round :=
  steps (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Plot.app (legal_cut J) (legal_auto V J)) (legal_auto X J)) (Plot.app (Plot.app (Plot.app (Grain.Pick.legal_sample J) (legal_auto s J)) (legal_auto p J)) a)) s
    (fun i => X.cut (p.sample i))
    (fun i j h => X.antitone ((p.has i).lt (p.has j) h).le)

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 100000 in
theorem legal_round : Legal (@round G κ C) := by unfold round; (set_option backward.isDefEq.respectTransparency false in
                                                                         let q10 := internalSpace Dyn
                                                                         have q77 := fun {q69 : HX.Obj C} {q70 : Grain G} (q71 : Flag q69) (q72 : Grain.Pick q70) (q73 : NSA.Obj.El (Grain.cell q70)) (q74 : NSA.Obj.El (Grain.cell q70))
                                                                           (q75 : Grain.right q70 q73 < Grain.right q70 q74) => have q76 := (Grain.Has.lt (@Grain.Pick.has G q70 q72 q73) (@Grain.Pick.has G q70 q72 q74) q75 :);
                                                                           (@antitone G κ C q69 q71 _ _ (LT.lt.le q76) :)
                                                                         have q95 := fun {q78 : HX.Obj C} {q79 : Grain G} (q80 : Flag q78) (q81 : Grain.Pick q79) (q82 : Probe) => have q93 := (fun (q83 : Probe) (q84 : NSA.Obj.El
                                                                           (Arr q83.obj q82.obj)) (q85 : NSA.Obj.El q83.obj → NSA.Obj.El (Grain.cell q79)) (q86 : Plot q85) => have q87 := (@legal_auto _ _ _
                                                                           (@Obj.instAllLegal G κ C) q78 q83 :); have q88 := (@legal_auto _ _ _ (@instAllLegal G κ C q78) q80 q83 :); have q89 := (Plot.app (Plot.app
                                                                           (@legal_cut G κ C q83) q87) q88 :); have q90 := (@legal_auto _ _ _ (@Grain.instAllLegal G) q79 q83 :); have q91 := (@legal_auto _ _ _
                                                                           (@Grain.Pick.instAllLegal G q79) q81 q83 :); have q92 := (Plot.app (Plot.app (@Grain.Pick.legal_sample G q83) q90) q91 :); (Plot.app q89 (Plot.app q92 q86) :) :);
                                                                           (@plot_fun q82 (fun i => NSA.Obj.El (Grain.cell q79)) (fun i x => Obj.Sub q78) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn (Grain.cell q79)) (fun i x =>
                                                                              Sub.instLawZoneSpace) (fun i i_1 => q80.cut (q81.sample i_1)) q93 :)
                                                                         let q98 := Space.hom (Space.hom q10 q10) (space C)
                                                                         let q101 := Space.hom (space C) q98
                                                                         exact fun (q1 : Probe) => have q103 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → HX.Obj C) (q5 : Plot q4) => have q100 := (fun
                                                                           (q6 : Probe) (q7 : NSA.Obj.El (Arr q6.obj q2.obj)) (q8 : NSA.Obj.El q6.obj → Grain G) (q9 : Plot q8) => have q97 := (fun (q11 : Probe) (q12 : NSA.Obj.El
                                                                           (Arr q11.obj q6.obj)) (q13 : (j : NSA.Obj.El q11.obj) → Flag (q4 (ieval q7 (ieval q12 j)))) (q14 : Plot q13) => have q68 := (fun (q15 : Probe) (q16 : NSA.Obj.El
                                                                           (Arr q15.obj q11.obj)) (q17 : (j : NSA.Obj.El q15.obj) → Grain.Pick (q8 (ieval q12 (ieval q16 j)))) (q18 : Plot q17) => have q19 := (Plot.app
                                                                           (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q20 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q15) q19 :); have q21 := (Plot.app
                                                                           (@legal_ieval_const q6.obj q2.obj q7 q15) q20 :); have q22 := (Plot.app (@legal_steps G κ C q15) (Plot.app (Plot.asLegal q5 q15) q21) :); have q23 := (Plot.app q22
                                                                           (Plot.app (Plot.asLegal q9 q15) q20) :); have q36 := (fun (q24 : Probe) (q25 : NSA.Obj.El (Arr q24.obj q15.obj)) (q26 : (j : NSA.Obj.El q24.obj) → NSA.Obj.El
                                                                           (Grain.cell (q8 (ieval q12 (ieval q16 (ieval q25 j)))))) (q27 : Plot q26) => have q28 := (Plot.app (@legal_ieval_const q24.obj q15.obj q25 q24) (plot_id q24) :);
                                                                           have q29 := (Plot.app (@legal_ieval_const q15.obj q11.obj q16 q24) q28 :); have q30 := (Plot.app (@legal_ieval_const q11.obj q6.obj q12 q24) q29 :);
                                                                           have q31 := (Plot.app (@legal_ieval_const q6.obj q2.obj q7 q24) q30 :); have q32 := (Plot.app (@legal_cut G κ C q24) (Plot.app (Plot.asLegal q5 q24) q31) :);
                                                                           have q33 := (Plot.app q32 (Plot.app (Plot.asLegal q14 q24) q29) :); have q34 := (Plot.app (@Grain.Pick.legal_sample G q24) (Plot.app (Plot.asLegal q9 q24) q30) :);
                                                                           have q35 := (Plot.app q34 (Plot.app (Plot.asLegal q18 q24) q28) :); (Plot.app q33 (Plot.app q35 q27) :) :); have q37 := (@plot_fun q15 (fun i => NSA.Obj.El
                                                                           (Grain.cell (q8 (ieval q12 (ieval q16 i))))) (fun i x => Obj.Sub (q4 (ieval q7 (ieval q12 (ieval q16 i))))) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn
                                                                           (Grain.cell (q8 (ieval q12 (ieval q16 i))))) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (q13 (ieval q16 i)).cut ((q17 i).sample i_1)) q36 :);
                                                                           have q46 : (∀ (q38 : NSA.Obj.El q15.obj) (q39 q41 : NSA.Obj.El (Grain.cell (q8 (ieval q12 (ieval q16 q38))))), Grain.right (q8 (ieval q12
                                                                             (ieval q16 q38))) q39 < Grain.right (q8 (ieval q12 (ieval q16 q38))) q41 → (q13 (ieval q16 q38)).cut ((q17 q38).sample q41) ≤ (q13 (ieval q16 q38)).cut
                                                                             ((q17 q38).sample q39)) := (fun (q38 : NSA.Obj.El q15.obj) => let q40 := (q8 (ieval q12 (ieval q16 q38)) :); (fun (q39 : NSA.Obj.El (Grain.cell q40))
                                                                           (q41 : NSA.Obj.El (Grain.cell q40)) (q42 : Grain.right q40 q39 < Grain.right q40 q41) => have q43 := (Grain.Has.lt (@Grain.Pick.has G q40 (q17 q38) q39)
                                                                           (@Grain.Pick.has G q40 (q17 q38) q41) q42 :); (@antitone G κ C (q4 (ieval q7 (ieval q12 (ieval q16 q38)))) (q13 (ieval q16 q38)) _ _ (LT.lt.le q43) :) :) :);
                                                                           have q47 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q23 q37) q46 (@plot_proof q15 _ q46) :);
                                                                           have q66 : (∀ (q48 : NSA.Obj.El q15.obj) (q49 : Probe), Plot fun (i : NSA.Obj.El q49.obj) (i_1 : NSA.Obj.El (Grain.cell (q8 (ieval q12 (ieval q16 q48))))) => (q13
                                                                             (ieval q16 q48)).cut ((q17 q48).sample i_1)) := (fun (q48 : NSA.Obj.El q15.obj) => let q53 := (q8 (ieval q12 (ieval q16 q48)) :); let q54 := (Grain.cell q53 :);
                                                                           let q56 := (q4 (ieval q7 (ieval q12 (ieval q16 q48))) :); (fun (q49 : Probe) => have q63 := (fun (q50 : Probe) (q51 : NSA.Obj.El (Arr q50.obj q49.obj))
                                                                           (q52 : NSA.Obj.El q50.obj → NSA.Obj.El q54) (q55 : Plot q52) => have q57 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) q56 q50 :); have q58 := (@legal_auto _ _ _
                                                                           (@instAllLegal G κ C q56) (q13 (ieval q16 q48)) q50 :); have q59 := (Plot.app (Plot.app (@legal_cut G κ C q50) q57) q58 :); have q60 := (@legal_auto _ _ _
                                                                           (@Grain.instAllLegal G) q53 q50 :); have q61 := (@legal_auto _ _ _ (@Grain.Pick.instAllLegal G q53) (q17 q48) q50 :); have q62 := (Plot.app (Plot.app
                                                                           (@Grain.Pick.legal_sample G q50) q60) q61 :); (Plot.app q59 (Plot.app q62 q55) :) :); (@plot_fun q49 (fun i => NSA.Obj.El q54) (fun i x =>
                                                                           Obj.Sub q56) q10 C.zoneSpace (fun i => instLawElInternalSpaceDyn q54) (fun i x => Sub.instLawZoneSpace) (fun i i_1 => (q13 (ieval q16 q48)).cut
                                                                           ((q17 q48).sample i_1)) q63 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q47 q66 (@plot_proof q15 _ q66) :) :); (@plot_fun q11 (fun i => Grain.Pick (q8 (ieval q12 i)))
                                                                           (fun i x => Flag (q4 (ieval q7 (ieval q12 i)))) (Space.hom q10 q10) (space C) (fun i => Grain.Pick.instLawHomInternalSpaceDyn) (fun i x => instLawSpace) (fun i p =>
                                                                           steps (q8 (ieval q12 i)) (fun i_1 => (q13 i).cut (p.sample i_1)) (q77 (q13 i) p) (q95 (q13 i) p)) q68 :) :); (@plot_fun q6 (fun i => Flag (q4 (ieval q7 i)))
                                                                           (fun i x => Grain.Pick (q8 i) → Flag (q4 (ieval q7 i))) (space C) q98 (fun i => instLawSpace) (fun i x => instLawForallHom) (fun i X p => steps (q8 i) (fun i_1 =>
                                                                           X.cut (p.sample i_1)) (q77 X p) (q95 X p)) q97 :) :); (@plot_fun q2 (fun i => Grain G) (fun i x => Flag (q4 i) → Grain.Pick x → Flag (q4 i)) q10 q101 (fun i =>
                                                                           Grain.instLawInternalSpaceDyn) (fun i x => instLawForallHom) (fun i {s} X p => steps s (fun i_1 => X.cut (p.sample i_1)) (q77 X p) (q95 X p)) q100 :) :);
                                                                           (@plot_fun q1 (fun i => HX.Obj C) (fun i x => {s : Grain G} → Flag x → Grain.Pick s → Flag x) (Space.prod.{2, 2} (internalSpace.{2} Dyn.{1})
                                                                              (Space.prod.{2, 2} (@zoneSpace G κ C) (@zoneSpace G κ C))) (Space.hom q10 q101) (fun i => instLawProdInternalSpaceDynZoneSpace) (fun i x => instLawForallHom)
                                                                              (fun i {V} {s} X p => steps s (fun i => X.cut (p.sample i)) (q77 X p) (q95 X p)) q103 :))

theorem round_on : (X.round p).On s := steps_on ..

theorem round_cell {i t} (h : s.Has i t) :
    (X.round p).cut t = X.cut (p.sample i) := steps_cell _ _ h

@[simp] theorem round_cut_right (i) :
    (X.round p).cut (s.right i) = X.cut (p.sample i) :=
  X.round_cell p (s.has_right i)

variable {X} {Y : W.Flag}

theorem On.round (hx : X.On s) : X.round p = X :=
  (round_on ..).ext hx fun i =>
    (round_cut_right ..).trans (hx.cell (p.has i))

theorem Within.cut_round (hx : X.Within s.lo s.hi) (t) :
    (X.round p).cut t = X.cut (p.snap t) := by
  rw [Grain.Pick.snap]
  split
  · exact X.round_cell p (Grain.has_cellAt _)
  · next h =>
      rcases le_or_gt t s.lo with lo | lo
      · rw [(X.round_on p).low lo,hx.low lo]
      · have hi : s.hi < t := not_le.mp (mt (And.intro lo) h)
        rw [(X.round_on p).high hi,hx.high hi]

theorem Within.round_cross_le (hx : X.Within s.lo s.hi) (hy : Y.Within s.lo s.hi)
    (h : V.Sub → W.Sub → G.R) (m : p.Minimizes (fun t => h (X.cut t) (Y.cut t)))
    (l : Legal h) :
    (X.round p).cross (Y.round p) h ≤ X.cross Y h := by
  (suffices q0 : ∀ (t : NSA.Obj.El (fixed ℝ)), h ((round X p).cut t) ((round Y p).cut t) - h (cut 0 t) (cut 0 t) ≤ h (X.cut t) (Y.cut t) - h (cut 0 t) (cut 0 t) from (by
      set_option backward.isDefEq.respectTransparency false in
      have q2 := cross_layer (round X p) (round Y p) _ (fun (q1 : Probe) => l q1)
      have q3 := congr (@congrArg _ (Scale.R G → Prop) _ _ LE.le q2) (cross_layer X Y _ (fun (q1 : Probe) => l q1))
      have q6 := fun (q5 : Probe) => l q5
      have q8 := fun (q4 : NSA.Obj.El (fixed ℝ)) => @id (Piece.Layer.Rule.Goal LE.le q4 ((crossDensity (round X p) (round Y p) h q6).val q4) ((crossDensity X Y h q6).val q4)) (q0 q4)
      exact Eq.mpr (id q3) (Piece.Layer.both q8)); intro t)
  rw [hx.cut_round,hy.cut_round]
  exact sub_le_sub (m.snap t) le_rfl

theorem Within.round_lift_le (hx : X.Within s.lo s.hi)
    (h : V.Sub → G.R) (m : p.Minimizes (fun t => h (X.cut t)))
    (l : Legal h) :
    (X.round p).lift h ≤ X.lift h :=
  hx.round_cross_le (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (l J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) p hx (fun x _ => h x) m

theorem Within.round_bounds (hx : X.Within s.lo s.hi)
    {d} (h : s.Fine d) (md : G.Mod d) :
    X.shift (-d) md.neg ≤ X.round p ∧ X.round p ≤ X.shift d md := by
  constructor <;> intro t <;> rw [cut_shift,hx.cut_round] <;>
    exact X.antitone (by (first
                          | (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             let q4 := Tropic.Step.zero q3
                             let q5 := Tropic.Op.sub q3 (Grain.Pick.snap p t) (t - -d)
                             let q6 := Tropic.Op.sub q3 (Grain.Pick.snap p t) (t + d)
                             let q7 : (Tropic.Basis q3) := { base := 19, env := Tropic.fork q3 3 (Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => -d) fun h => d) (Tropic.fork q3 2 (fun h => q4) fun h => t - -d)) (Tropic.fork q3 5
                               (Tropic.fork q3 4 (fun h => t) fun h => q5) (Tropic.fork q3 6 (fun h => Grain.Pick.snap p t) (Tropic.fork q3 7 (fun h => t + d) fun h => q6))) }
                             have q8 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 0 (-d) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 1 d 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 2 q4 19 rfl rfl) (Tropic.Op.negRow q3 d)
                             have q9 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q7 3 (t - -d) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 0 (-d) 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 4 t 19 rfl rfl) (Tropic.Op.subRow q3 t (-d))
                             have q10 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ q9
                             have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q3 q7 _ (@Tropic.Lin.radd q3 q7 q5 _ (@Tropic.spot_intro q3 q7 5 q5 19 rfl rfl) _ _ (Tropic.spot_intro q3 q7 3 (t - -d) 19 rfl rfl) _ _
                               (@Tropic.spot_intro q3 q7 6 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _))) _ (@Tropic.Lin.rzPlus q3 q7 _ (@Tropic.Lin.radd q3 q7 t _ (Tropic.spot_intro q3 q7 4 t 19 rfl rfl) d _
                               (Tropic.spot_intro q3 q7 1 d 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 7 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q3 q7 q6 _ (@Tropic.spot_intro q3 q7 8 q6 19 rfl rfl) _ _
                               (@Tropic.spot_intro q3 q7 7 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q3 q7 6 _ 19 rfl rfl) (@Tropic.Op.subRow q3 _ _)))
                             have q12 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
                             have q13 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q4)
                             have q14 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q7 2 q4 19 rfl rfl) q13
                             have q15 := @Iff.mp _ (Tropic.Good q3 true true q6) (Tropic.Op.leSub q3 (Grain.Pick.snap p t) (t + d)) (And.right (Grain.Pick.snap_bounds p h t))
                             have q16 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q3 q7 8 q6 19 rfl rfl) q15
                             have q17 := Tropic.Lin.plus q3 q7 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) q16
                             have q21 := fun (q1 : ¬Grain.Pick.snap p t ≤ t - -d) => have q19 := (fun (q18 : Tropic.Good q3 true true q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) q18) :);
                               (Tropic.Lin.finish q3 q7 true q5 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                  (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7)))
                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))))
                                  (Tropic.Lin.plus _ _ _ _ _ q12 _ q17) 0 (@Tropic.checked q3 q7 _ 19 rfl rfl) q19 :)
                             exact Classical.byContradiction q21)
                          | (set_option backward.isDefEq.respectTransparency false in
                             have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                             let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                             have q4 := @Iff.mpr _ (Tropic.Good q3 true true (Tropic.Op.sub q3 (t - d) (Grain.Pick.snap p t))) (Tropic.Op.leSub q3 (t - d) (Grain.Pick.snap p t)) (@Iff.mp _ _ (Tropic.Op.leSub q3 (t - d)
                               (Grain.Pick.snap p t)) (@And.left _ _ (@Grain.Pick.snap_bounds G s p d h t)))
                             exact Classical.byContradiction (fun (q1 : ¬t - d ≤ Grain.Pick.snap p t) => q1 q4))))

theorem round_mono {X' : V.Flag} (h : X ≤ X') : X.round p ≤ X'.round p := by
  intro t
  rcases s.cases t with k | k | ⟨i,k⟩
  · rw [(X'.round_on p).low k]; exact le_top
  · rw [(X.round_on p).high k]; exact bot_le
  · rw [X.round_cell p k,X'.round_cell p k]; exact h _

theorem Within.round {a b} (hx : X.Within a b) (ha : a ∈ s) (hb : b ∈ s) :
    (X.round p).Within a b := by
  have ma := s.mod ha
  have mb := s.mod hb
  obtain ⟨l,r⟩ := (within_iff X a b ma mb).mp hx
  exact (within_iff _ _ _ ma mb).mpr
    ⟨by simpa [(on_const ha).round] using round_mono p l,
     by simpa [(on_const hb).round] using round_mono p r⟩

theorem round_inf (X X' : V.Flag) :
    (X ⊓ X').round p = X.round p ⊓ X'.round p :=
  (round_on ..).ext ((X.round_on p).inf (X'.round_on p)) fun i => by simp


theorem round_sup (X X' : V.Flag) :
    (X ⊔ X').round p = X.round p ⊔ X'.round p :=
  (round_on ..).ext ((X.round_on p).sup (X'.round_on p)) fun i => by simp

theorem _root_.OAI.NumberTheory.RankCircuits.HX.CutMap.map_round (f : CutMap V W) (X : V.Flag) (p : s.Pick) :
    f.map (X.round p) = (f.map X).round p :=
  ((X.round_on p).map f).ext (round_on ..) fun i => by simp

end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits

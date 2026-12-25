-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.PlateBuild.Pull

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.EllipticRank.PlateBuild
open OAI.NumberTheory.RankCircuits NSA Growth Engine HX Little
set_option synthInstance.maxSize 4096

open Scale
attribute [local implicit_reducible] Knobs.prod Knobs.pi font
variable {D G : Scale} {kx : Sig G} {C : HX G kx} {h : D ≤ G} {X : C.Obj}
variable {p : Plate h X}
variable {A B R T : Wire D}

open scoped Classical

/-- Projection diagonal on a line. -/
def pad (l : Line R) (U : Region letters) : Arr R R :=
  ⟨fun i j => if Key.store (l j) ∈ U ∧ i = j then 1 else 0, by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_ite (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp
                                                                 ((ρ : (ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) × Alphabet.Store ρ.1.2) (fun ρ => ρ.2 ∈ ρ.1.2) (Transfer.Prog.plot_push
                                                                 ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Alphabet.Store ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set
                                                                 (Alphabet.Store ρ.2)) (regions letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) U) J_1) (Transfer.Prog.plot_read
                                                                 ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Key ρ.2) (fun ρ => Alphabet.Store ρ.1.2) (fun ρ => ρ.2.store) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × Alphabet) (fun ρ =>
                                                                 Alphabet.Key ρ.2) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) J_1) (Plot.app
                                                                 (legal_ieval_const l J_1) ‹Plot x_1›)))))) (Plot.app (Plot.app (Plot.app (legal_internal_eq J_1) (legal_auto R.ix J_1)) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
                                                                 (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)) (legal_auto 1 J_1) (legal_auto 0 J_1)⟩

lemma scan_pad (l m : Line R) (x y : Sigil p A) (U : Region letters)
    (onR : ∀ i j, Key.store (l j) ∈ U → cell x i (l j) = cell y i (m j))
    (offR : ∀ i j, Key.store (l j) ∉ U → cell x i (l j) = 0) :
    scan l x = (scan m y).comp (run h X (pad l U)) := by
  unfold scan; rw [←run_comp]
  refine congrArg _ (MatZ.eq_of_entries fun i j => ?_)
  rw [MatZ.comp_entry,Integer.sum_eq_single j _ ?_ ?_]
  · by_cases h : Key.store (l j) ∈ U
    · simp [form,pad,h,onR i j h]
    · simp [form,pad,h,offR i j h]
  · intro k e; simp [pad,e]
  · exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Integer.legal_mul J) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto A.ix J)) (legal_auto R.ix J)) (plot_proof fun i =>
      A.small)) (plot_proof fun i => R.small)) (legal_auto (form m y) J)) (legal_auto i J)) ‹Plot x›)) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J) (legal_auto R.ix J)) (legal_auto R.ix J))
    (plot_proof fun i => R.small)) (plot_proof fun i => R.small)) (legal_auto (pad l U) J)) ‹Plot x›) (legal_auto j J))

lemma stable_cut (U : Region letters) : Stable (budget p) (cut U) := fun _ _ hx => hx.cut U

lemma scan_cut (l : Line R) (U) (x : Sigil p A) :
    scan l (act (stable_cut U) x) = (scan l x).comp (run h X (pad l U)) :=
  scan_pad l l _ _ U (fun _ _ e => Subtype.ext (by simp [cell,act,Expr.row_cut,e]))
    (fun _ _ e => Subtype.ext (by simp [cell,act,Expr.row_cut,e]))

variable (f : Socket letters) {d : ℝˢ}

/-- Rename a whole line. -/
def sendLine (d : ℝˢ) (l : Line R) : Line R := opack (fun j => Key.rename f d (l j))

lemma sendLine_apply (d : ℝˢ) (l : Line R) (j) :
    sendLine f d l j = Key.rename f d (l j) :=
  opack_apply (f := fun j => Key.rename f d (l j)) (by exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((ρ : (_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) × Alphabet.Key ρ.1.1.2) (fun ρ =>
                                                         Alphabet.Key ρ.1.1.1.2) (fun ρ => Alphabet.Key.rename ρ.1.1.2 ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ =>
    Alphabet.Key ρ.1.1.2) (legal_auto (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets letters)
    (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) f) d) J) (Plot.app (legal_ieval_const l J) ‹Plot x›))) j

lemma rows_peek : RowsMap (p := p) (Stable.peek f) := by
  intro R l
  refine ⟨sendLine f 0 l,Little.id R, fun x => ?_⟩
  rw [run_id,Hom.comp_id]
  unfold scan
  refine congrArg _ (MatZ.eq_of_entries fun i j => Subtype.ext ?_)
  simp [form_apply,sendLine_apply,act]
  rw [sendLine_apply,Key.tag_rename]

lemma cell_post (md : D.Mod d) (x : Sigil p A) (i) (j : Key letters) :
    cell (act (Stable.post f md) x) i (j.rename f d) = cell x i j :=
  Subtype.ext (by simp [cell,act]; rw [Key.tag_rename])

lemma scan_post (md : D.Mod d) (x : Sigil p A) (l : Line R) :
    scan (sendLine f d l) (act (Stable.post f md) x) = scan l x := by
  unfold scan; refine congrArg _ (MatZ.eq_of_entries fun _ _ => ?_)
  simp [form,sendLine_apply,cell_post f md]

/-- A matching receiver. -/
lemma back_exists (d : ℝˢ) {I : NSA.Obj} (l : I ⟶ᵢ keys letters) :
    ∃ m : I ⟶ᵢ keys letters, ∀ j, Key.store (l j) ∈ f.range →
      Key.rename f d (m j) = l j := by
  (suffices q0 : ∀ {I : Type u_1} (f : Alphabet.Socket font) (l : I → Alphabet.Key font) (d : ℝ), ∃ (m : I → Alphabet.Key font), ∀ (j : I), (l j).store ∈ Set.range (DFunLike.coe f) → Alphabet.Key.rename f d (m j) = l j from (by
      set_option backward.isDefEq.respectTransparency false in
      let q7 := keys letters
      let q13 := NSA.Arr I q7
      have q62 := fun (q1 : ShelfModel.Stage) => have q60 := (fun (q2 : ShelfModel.Sample → Type u_1) (q3 : Rep q1 I q2) => have q6 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ q2
        (@Transfer.Prog.models_empty q1) q3 :); have q8 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font) q6 (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) :); have q9 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q8 :); have q58 := (fun
        (q4 : ShelfModel.Sample → Alphabet.Socket font) (q5 : Rep q1 f q4) => have q57 := (fun (q10 : Reidx q1) (q11 : (i : ShelfModel.Sample) → q2 (q10.run i) → Alphabet.Key font) (q12 : Rep q10.stage l q11) =>
        have q16 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i => q2 (q10.run i)) (@Transfer.Prog.models_empty q10.stage) (Rep.reidx q3 q10) :); have q17 := (Transfer.Prog.models_push _
        (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _ (fun i => Alphabet.Key font) q16 (@Transfer.Prog.rep_readType _ _ _ _ _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q10.stage)
        (@Transfer.tr_std _ _ _))) :); have q18 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.1.2 → ρ.2) _ _ q17 :); have q55 := (fun (q14 : ShelfModel.Sample → ℝ) (q15 : Rep q10.stage d q14) => have q49 := (fun (q19 : NSA.Obj.El q13)
        (q20 : Reidx q10.stage) (q21 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run i)) → Alphabet.Key font) (q22 : Rep q20.stage q19 q21) => have q47 := (fun (q23 : NSA.Obj.El I) (q24 : Reidx q20.stage)
        (q25 : (i : ShelfModel.Sample) → q2 (q10.run (q20.run (q24.run i)))) (q26 : Rep q24.stage q23 q25) => have q27 := (Transfer.Prog.models_push _ (fun ρ => Alphabet) (fixed Alphabet) _ letters _ (fun i => font)
        (@Transfer.Prog.models_empty q24.stage) (@Transfer.tr_std q24.stage Alphabet font) :); have q28 := (Transfer.Prog.models_push _ (fun ρ => Alphabet.Socket ρ.2) (sockets letters) _ f _ (fun i => q4 (q10.run (q20.run (q24.run i)))) q27
        (Rep.reidx (Rep.reidx (Rep.reidx q5 q10) q20) q24) :); have q29 := (Transfer.Prog.rep_read _ _ _ _ _ (@Socket.range._proof_1 letters f) _ q28 :); have q30 := (Transfer.Prog.models_push _ (fun ρ => Set (Alphabet.Store ρ.2))
        (regions letters) _ (Socket.range f) _ (fun i => Set.range (DFunLike.coe (q4 (q10.run (q20.run (q24.run i)))))) q27 q29 :); have q31 := (Transfer.Prog.models_push _ (fun ρ => Type u_1) (GermKit.U.standard (Type u_1)) _ I _ (fun i =>
        q2 (q10.run (q20.run (q24.run i)))) (@Transfer.Prog.models_empty q24.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q10) q20) q24) :); have q32 := (Transfer.Prog.models_push _ (fun ρ => Type 1) (GermKit.U.standard (Type 1)) _ q7 _
        (fun i => Alphabet.Key font) q31 (@Transfer.Prog.rep_readType _ _ _ _ _ q27) :); have q33 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.2 → ρ.2) q13 _ l _ (fun i => q11 (q20.run (q24.run i))) q32 (Rep.reidx
        (@Rep.reidx _ q13 _ l q11 q12 q20) q24) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q33 q26 :); have q35 := (Transfer.Prog.rep_read _ _ _ _ _ (@ieval._proof_1 I q7 l q23) _ q34 :);
        have q36 := (@Transfer.Prog.models_push q24.stage ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Key ρ.2) q7 (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (ieval l q23) (fun i =>
        ⟨PUnit.unit, font⟩) (fun i => q11 (q20.run (q24.run i)) (q25 i)) q27 q35 :); have q37 := (Transfer.Prog.rep_read _ _ _ _ _ (@Key.store._proof_1 letters (ieval l q23)) _ q36 :); have q38 := (@Transfer.Prog.models_push q24.stage
        ((ρ : (_ : PUnit.{1}) × Alphabet) × Set (Alphabet.Store ρ.2)) (fun ρ => Alphabet.Store ρ.1.2) (stores letters) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Set (Alphabet.Store ρ.2)) (regions letters)
        (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) (Socket.range f)) (Key.store (ieval l q23)) (fun i => ⟨⟨PUnit.unit, font⟩, Set.range (DFunLike.coe (q4 (q10.run (q20.run
        (q24.run i)))))⟩) (fun i => (q11 (q20.run (q24.run i)) (q25 i)).store) q30 q37 :); have q39 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.2 ∈ ρ.1.2) _ _ q38 :); have q40 := (Transfer.Prog.models_push _ (fun ρ =>
        ρ.1.2 → ρ.2) q13 _ q19 _ (fun i => q21 (q24.run i)) q32 (@Rep.reidx _ q13 _ q19 q21 q22 q24) :); have q41 := (Transfer.Prog.models_push _ (fun ρ => ρ.1.1.2) I _ q23 _ q25 q40 q26 :); have q42 := (Transfer.Prog.rep_read _ _ _ _ _
        (@ieval._proof_1 I q7 q19 q23) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ d _ (fun i => q14 (q20.run (q24.run i))) q28 (Rep.reidx (Rep.reidx q15 q20) q24) :);
        have q44 := (@Transfer.Prog.models_push q24.stage ((_ : (ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2) × ℝ) (fun ρ => Alphabet.Key ρ.1.1.2) q7 (Transfer.Prog.push ((ρ : (_ : PUnit.{1}) × Alphabet) × Alphabet.Socket ρ.2)
        (fun ρ => ℝ) (fixed ℝ) (Transfer.Prog.push ((_ : PUnit.{1}) × Alphabet) (fun ρ => Alphabet.Socket ρ.2) (sockets letters) (Transfer.Prog.push PUnit.{1} (fun ρ => Alphabet) (fixed Alphabet) Transfer.Prog.empty letters) f) d)
        (ieval q19 q23) (fun i => ⟨⟨⟨PUnit.unit, font⟩, q4 (q10.run (q20.run (q24.run i)))⟩, q14 (q20.run (q24.run i))⟩) (fun i => q21 (q24.run i) (q25 i)) q43 q42 :); have q45 := (Transfer.Prog.rep_read _ _ _ _ _
        (@Key.rename._proof_1 letters f d (ieval q19 q23)) _ q44 :); have q46 := (Transfer.tr_eq _ _ (Key.rename f d (ieval q19 q23)) (ieval l q23) _ _ q45 q35 :); (Transfer.tr_arrow _ _ _ _ q39 q46 :) :); (Transfer.tr_all _ _ (fun j =>
        Key.store (ieval l j) ∈ Socket.range f → Key.rename f d (ieval q19 j) = ieval l j) (fun i j => (q11 (q20.run i) j).store ∈ Set.range (DFunLike.coe (q4 (q10.run (q20.run i)))) → Alphabet.Key.rename (q4 (q10.run (q20.run i))) (q14
        (q20.run i)) (q21 i j) = q11 (q20.run i) j) (Rep.reidx (Rep.reidx q3 q10) q20) q47 :) :); have q50 := (@Transfer.tr_ex q10.stage q13 (fun i => q2 (q10.run i) → Alphabet.Key font) (fun m => ∀ (j : NSA.Obj.El I), Key.store
        (ieval l j) ∈ Socket.range f → Key.rename f d (ieval m j) = ieval l j) (fun i m => ∀ (j : q2 (q10.run i)), (q11 i j).store ∈ Set.range (DFunLike.coe (q4 (q10.run i))) → Alphabet.Key.rename (q4 (q10.run i)) (q14 i)
        (m j) = q11 i j) q18 q49 :); have q53 := (fun (q51 : ShelfModel.Sample) => @q0 (q2 (q10.run q51)) (q4 (q10.run q51)) (q11 q51) (q14 q51) :); (Transfer.doneBase q10.stage _ (Transfer.finish _ _ q50 q53) :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q10.stage Type ℝ) q55 :) :); (Transfer.discharge _ _ q13 _ _ q9 q57 :) :); (Transfer.dischargeFixed _ _ (sockets letters) _ _ (@Transfer.Prog.rep_readType q1 _ _ _ _
        (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 _ _))) q58 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type (u_1 + 1)) (Type u_1)) q60 :)
      exact Transfer.doneClose _ _ q62); clear f back_exists d I l; intro I f l d)
  have h (j : I) : ∃ k : font.Key, (l j).store ∈ Set.range f → k.rename f d = l j := by
    generalize l j = k
    by_cases h : k.store ∈ Set.range f
    · obtain ⟨x,h⟩ := h
      refine ⟨⟨k.tag,k.time-d,x⟩,fun _ => ?_⟩
      simp [Alphabet.Key.rename,h]
    · exact ⟨k,fun e => (h e).elim⟩
  exact Classical.skolem.mp h

/-- Substitution property for posting (rename into socket, adjust time). -/
lemma rows_post (md : D.Mod d) : RowsMap (p := p) (Stable.post f md) := by
  intro R l
  obtain ⟨m,k⟩ := back_exists f d l
  refine ⟨m,pad l f.range,fun x => ?_⟩
  apply scan_pad
  · intro i j t; rw [←k j t]; exact cell_post f md x i _
  · intro i j t
    exact Subtype.ext (by simp [cell,act,Expr.row_post_off _ _ _ _ _ _ t])

lemma spread_peel (i : Socket letters) (md : D.Mod d) :
    Spread (p := p) ((Stable.post i md).mul (Stable.peek f)) :=
  ((rows_post i md).mul (rows_peek f)).spread

lemma sol_post (md : D.Mod d) (l : Line R) (g : File p) :
    sol (sendLine f d l) (load (Stable.post f md) g) = sol l g := by
  rw [sol_load _ _ _ l (Little.id R), run_id]
  · ext; rw [Hom.mem_preimage,Hom.id_apply]
  intro c _
  rw [run_id,Hom.comp_id]
  exact scan_post f md _ _

/-- Price is even invariant: also test on the renamed line. -/
lemma price_post (md : D.Mod d) (g : File p) :
    price (load (Stable.post f md) g) = price g := by
  refine le_antisymm ((rows_post f md).spread.price_le g) ?_
  let l := line (spine g)
  refine le_trans ?_ (height_le (sendLine f d l))
  rw [height,sol_post f md]
  exact le_rfl

lemma scope_post (md : D.Mod d) (g : File p) (x : Sigil p A) :
    scope (load (Stable.post f md) g) (act (Stable.post f md) x) = scope g x := by
  refine le_antisymm ((rows_post f md).spread.scope_le g x) ?_
  let l := line (spine g ⊔ keysOf x)
  refine le_trans ?_ (reach_le (sendLine f d l))
  rw [reach,scan_post f md,sol_post f md]
  exact le_rfl

end OAI.NumberTheory.EllipticRank.PlateBuild

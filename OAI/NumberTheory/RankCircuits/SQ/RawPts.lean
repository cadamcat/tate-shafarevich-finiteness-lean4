-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module

public import OAI.NumberTheory.RankCircuits.Flags.VolView

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj

open Growth NSA Arena
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

/-- Regularized probability, finest view. -/
abbrev unitView (V : C.Obj) : C.View G := V.volView G le_rfl

theorem legal_unitView : Legal (@unitView G κ C) := by unfold unitView; exact fun I => plot_fun fun J r x a => (Plot.app (Plot.app (legal_volView J) a :) (plot_proof fun i => unitView._proof_1) :)

variable (V)

theorem carrier_unitView : V.unitView.carrier = V := rfl
theorem unit_unitView : V.unitView.unit = V.volumeUnit := rfl

theorem read_unitView (x) : V.unitView.read x = x / V.volumeUnit := by
  rw [Chart.read, Chart.rel, V.unit_unitView]
  rw [Scale.res_val]

theorem mass_unitView : V.unitView.mass = V.dim / V.volumeUnit := by
  rw [Arena.Obj.mass_eq, V.read_unitView]

theorem mass_unitView_le : V.unitView.mass ≤ 1 := by
  rw [V.mass_unitView]
  exact (div_le_one V.volumeUnit_pos).mpr V.dim_le_volumeUnit

namespace Flag

variable {V} (X Y : V.Flag)
variable {a : ℝˢ}


abbrev finePt := V.fine.project X X.fits_same

theorem legal_finePt : Legal (@finePt G κ C) := by unfold finePt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Obj.legal_project J_1) (Plot.app (legal_fine J_1) (Plot.app
                                                     (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1) (plot_proof fun i => fits_same (x_1 i))

abbrev d := X.finePt.d Y.finePt
theorem d_def : X.d Y = X.finePt.d Y.finePt := rfl
theorem legal_d : Legal (@d G κ C) := by unfold d; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_d J_2) (Plot.app (legal_fine J_2) (Plot.app
                                           (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_finePt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app
                                           (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app
  (legal_finePt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev owe := X.finePt.owe Y.finePt
theorem owe_def (a) : X.owe Y a = X.finePt.owe Y.finePt a := rfl
theorem legal_owe : Legal (@owe G κ C) := by unfold owe; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_owe J_2) (Plot.app (legal_fine J_2)
                                               (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_finePt J_2) (Plot.app (Plot.asLegal a J_2)
                                               (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.app (legal_finePt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev tail := X.finePt.tail Y.finePt
theorem tail_def (a) : X.tail Y a = X.finePt.tail Y.finePt a := rfl
theorem legal_tail : Legal (@tail G κ C) := by unfold tail; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_tail J_2) (Plot.app (legal_fine J_2)
                                                 (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_finePt J_2) (Plot.app
                                                 (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                 (plot_id J_2))))) (Plot.app (Plot.app (legal_finePt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev norm := X.finePt.norm
theorem norm_def : X.norm = X.finePt.norm := rfl
theorem legal_norm : Legal (@norm G κ C) := by unfold norm; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Pt.legal_norm J_1) (Plot.app (legal_fine J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                                 (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_finePt J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)

@[simp] theorem finePt_zero : (0 : V.Flag).finePt = 0 := V.fine.project_zero

theorem finePt_const (m : G.Mod a) : (V.const a m).finePt = V.fine.const (G.res a) :=
  V.fine.project_const m

theorem finePt_inf : (X ⊓ Y).finePt = X.finePt ⊓ Y.finePt :=
  V.fine.project_inf X.fits_same Y.fits_same

theorem finePt_sup : (X ⊔ Y).finePt = X.finePt ⊔ Y.finePt :=
  V.fine.project_sup X.fits_same Y.fits_same

theorem finePt_add : (X + Y).finePt = X.finePt + Y.finePt :=
  V.fine.project_add X.fits_same Y.fits_same


theorem finePt_scale (m : G.Mod a) :
    (X.scale a m).finePt = G.res a • X.finePt :=
  V.fine.project_scale X.fits_same m

theorem finePt_shift (m : G.Mod a) :
    (X.shift a m).finePt = X.finePt.shift (G.res a) :=
  V.fine.project_shift X.fits_same m

theorem finePt_seg (m : G.Mod a) :
    (X.seg Y a).finePt = X.finePt.seg Y.finePt (G.res a) :=
  V.fine.project_seg X.fits_same Y.fits_same m

theorem finePt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).finePt = X.finePt.clip (G.res a) :=
  V.fine.project_clip X.fits_same m n

theorem finePt_mono : Monotone (@finePt G κ C V) :=
  fun _ _ => V.fine.project_mono

theorem box.finePt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.finePt.box (G.res a) :=
  V.fine.box_project m h

abbrev unitPt := V.unitView.project X X.fits_same

theorem legal_unitPt : Legal (@unitPt G κ C) := by unfold unitPt; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Plot.app (Obj.legal_project J_1) (Plot.app (legal_unitView J_1) (Plot.app
                                                     (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) a_1) (plot_proof fun i => fits_same (x_1 i))

abbrev nd := X.unitPt.d Y.unitPt
theorem nd_def : X.nd Y = X.unitPt.d Y.unitPt := rfl
theorem legal_nd : Legal (@nd G κ C) := by unfold nd; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_d J_2) (Plot.app (legal_unitView J_2)
                                             (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2)
                                             (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev nd₁ := X.unitPt.d₁ Y.unitPt
theorem nd₁_def : X.nd₁ Y = X.unitPt.d₁ Y.unitPt := rfl
theorem legal_nd₁ : Legal (@nd₁ G κ C) := by unfold nd₁; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_d₁ J_2) (Plot.app (legal_unitView J_2)
                                               (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2)
                                               (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app
  (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev npair := X.unitPt.pair Y.unitPt
theorem npair_def : X.npair Y = X.unitPt.pair Y.unitPt := rfl
theorem legal_npair : Legal (@npair G κ C) := by unfold npair; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_pair J_2) (Plot.app
                                                   (legal_unitView J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_unitPt J_2)
                                                   (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) a_2)

abbrev nowe := X.unitPt.owe Y.unitPt
theorem nowe_def (a) : X.nowe Y a = X.unitPt.owe Y.unitPt a := rfl
theorem legal_nowe : Legal (@nowe G κ C) := by unfold nowe; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_owe J_2) (Plot.app (legal_unitView J_2)
                                                 (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app
                                                 (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                 (plot_id J_2))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) a_2)

abbrev ntail := X.unitPt.tail Y.unitPt
theorem ntail_def (a) : X.ntail Y a = X.unitPt.tail Y.unitPt a := rfl
theorem legal_ntail : Legal (@ntail G κ C) := by unfold ntail; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => Plot.app (Plot.app (Plot.app (Pt.legal_tail J_2) (Plot.app
                                                   (legal_unitView J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_unitPt J_2)
                                                   (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal a_1 J_2) (Plot.app
                                                   (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (legal_unitPt J_2) (Plot.app (Plot.asLegal a J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2)
  (plot_id J_2))))) a_2)

abbrev nnorm := X.unitPt.norm
theorem nnorm_def : X.nnorm = X.unitPt.norm := rfl
theorem legal_nnorm : Legal (@nnorm G κ C) := by unfold nnorm; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Pt.legal_norm J_1) (Plot.app (legal_unitView J_1) (Plot.app (Plot.asLegal a J_1)
                                                   (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_unitPt J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)

abbrev ntr := X.unitPt.tr
theorem ntr_def : X.ntr = X.unitPt.tr := rfl
theorem legal_ntr : Legal (@ntr G κ C) := by unfold ntr; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Plot.app (Plot.app (Pt.legal_tr J_1) (Plot.app (legal_unitView J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app
                                               (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (legal_unitPt J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1)))) a_1)

@[simp] theorem unitPt_zero : (0 : V.Flag).unitPt = 0 := V.unitView.project_zero

theorem unitPt_const (m : G.Mod a) : (V.const a m).unitPt = V.unitView.const (G.res a) :=
  V.unitView.project_const m

theorem unitPt_inf : (X ⊓ Y).unitPt = X.unitPt ⊓ Y.unitPt :=
  V.unitView.project_inf X.fits_same Y.fits_same

theorem unitPt_sup : (X ⊔ Y).unitPt = X.unitPt ⊔ Y.unitPt :=
  V.unitView.project_sup X.fits_same Y.fits_same

theorem unitPt_add : (X + Y).unitPt = X.unitPt + Y.unitPt :=
  V.unitView.project_add X.fits_same Y.fits_same


theorem unitPt_scale (m : G.Mod a) :
    (X.scale a m).unitPt = G.res a • X.unitPt :=
  V.unitView.project_scale X.fits_same m

theorem unitPt_shift (m : G.Mod a) :
    (X.shift a m).unitPt = X.unitPt.shift (G.res a) :=
  V.unitView.project_shift X.fits_same m

theorem unitPt_seg (m : G.Mod a) :
    (X.seg Y a).unitPt = X.unitPt.seg Y.unitPt (G.res a) :=
  V.unitView.project_seg X.fits_same Y.fits_same m

theorem unitPt_clip (m : G.Mod a) (n : 0 ≤ a) :
    (X.clip a m).unitPt = X.unitPt.clip (G.res a) :=
  V.unitView.project_clip X.fits_same m n

theorem unitPt_mono : Monotone (@unitPt G κ C V) :=
  fun _ _ => V.unitView.project_mono

theorem box.unitPt {X : V.Flag} (h : X.box a) (m : G.Mod a) :
    X.unitPt.box (G.res a) :=
  V.unitView.box_project m h

theorem tr_finePt : X.finePt.tr = X.tr := by
  rw [finePt, Arena.Obj.tr_project, V.read_fine]
theorem pair_finePt : X.finePt.pair Y.finePt = X.pair Y := by
  rw [finePt, finePt, Arena.Obj.pair_project, V.read_fine]
theorem d₁_finePt : X.finePt.d₁ Y.finePt = X.d₁ Y := by
  rw [finePt, finePt, Arena.Obj.d₁_project, V.read_fine]

theorem d_sq_pair : (X.d Y)^2 = X.pair X + Y.pair Y - 2 * X.pair Y := by
  rw [d, Pt.d_sq_pair, pair_finePt, pair_finePt, pair_finePt]

theorem owe_zero : X.owe Y 0 = X.over Y := by
  rw [owe, finePt, finePt, Arena.Obj.owe_zero_project, V.read_fine]
theorem owe_eq (m : G.Mod a) : X.owe Y (G.res a) = (X.shift a m).over Y := by
  rw [← owe_zero, owe, owe, finePt_shift, Pt.owe_shift, zero_add]
theorem owe_eq_val (x : G.R) : X.owe Y x = (X.shift x x.mod).over Y := by
  simpa only [Scale.res_val] using X.owe_eq Y x.mod
theorem tail_eq_val (x : G.R) : X.tail Y x = (X.shift x x.mod ⊔ Y).d Y := by
  rw [d, finePt_sup, finePt_shift, Scale.res_val]
  rfl
theorem d_zero : X.d 0 = X.norm := by rw [d, finePt_zero]; rfl

theorem ntr_eq : X.ntr = X.tr / V.volumeUnit := by
  rw [ntr, unitPt, Arena.Obj.tr_project, V.read_unitView]
theorem npair_eq : X.npair Y = X.pair Y / V.volumeUnit := by
  rw [npair, unitPt, unitPt, Arena.Obj.pair_project, V.read_unitView]
theorem nd₁_eq : X.nd₁ Y = X.d₁ Y / V.volumeUnit := by
  rw [nd₁, unitPt, unitPt, Arena.Obj.d₁_project, V.read_unitView]
theorem nd_sq : (X.nd Y)^2 = (X.d Y)^2 / V.volumeUnit := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := nd X Y ^ 2
   let q3 := volumeUnit V
   let q4 := d X Y ^ 2 / q3
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : (Cash.Proof.Setup (Scale.R G)) := { f := Scale.instFieldR, o := Scale.instLinearOrderR, h := q6 }
   have q8 := @Cash.Rules.div_rule (Scale.R G) q7 (d X Y ^ 2) q3
   let q9 := Pt.d (finePt X) (finePt Y)
   have q10 := Cash.Proof.preB q9 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q7 Cash.Proof.eps)
   have q11 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Eq.trans _ _ _ _ (@d_def G κ C V X Y) (@Cash.Proof.normAtom _ _ _))) q11
   let q13 := q3⁻¹
   have q14 := @Cash.Proof.epsL (Scale.R G) q7 (Cash.Proof.pre q13 1 Cash.Proof.eps)
   have q15 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q9 _ _ _ 2 q14) rfl
   have q16 := Cash.Proof.normMul _ _ _ _ _ q12 (@Cash.Proof.normAtom (Scale.R G) q7 q13) q15
   let q17 := unitPt X
   let q18 := unitPt Y
   let q19 := Pt.d q17 q18
   have q20 := Cash.Proof.preB q19 _ _ _ 1 1 (@Cash.Proof.epsL (Scale.R G) q7 Cash.Proof.eps)
   have q21 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
   have q22 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne _ _ _ _ (@Eq.trans _ _ _ _ (@nd_def G κ C V X Y) (@Cash.Proof.normAtom _ _ _))) q21
   let q23 := Cash.Proof.pre q19 2 Cash.Proof.eps
   have q24 := @Cash.Proof.cLeaf (Scale.R G) q7 q23 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q25 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q8 q16) (Cash.Proof.normNeg _ _ _ q22 q24) (@Cash.Proof.ajs _ _ _ _)
   have q26 := fun (q5 : Cash.Proof.cmp Cash.Proof.Kind.gt q2 q4) => Cash.Proof.certify _ _ _ _ q25 q5
   let q28 := Cash.Proof.pre q9 2 (Cash.Proof.pre q13 1 Cash.Proof.eps)
   have q29 := @Cash.Proof.cLeaf (Scale.R G) q7 q28 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q30 := Cash.Proof.leaf ⟨1, 0, 0⟩ q23
   let q31 := Cash.Proof.leaf ⟨0, 1, 0⟩ q28
   have q32 := Cash.Proof.normSub _ _ _ _ _ q22 (Cash.Proof.normNeg _ _ _ (Eq.trans q8 q16) q29) (@Cash.Proof.aj (Scale.R G) q7 q30 q31)
   have q33 := fun (q27 : Cash.Proof.cmp Cash.Proof.Kind.gt q4 q2) => Cash.Proof.certify _ _ _ _ q32 q27
   let q35 := Cash.Proof.leaf ⟨0, 1, 0⟩ q23
   let q36 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
   have q37 := @Cash.Rules.div_rule (Scale.R G) q7 (pair X Y) q3
   let q38 := Cash.Proof.pre (pair X Y) 1 Cash.Proof.eps
   have q39 := Cash.Proof.preR q13 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q38)
   have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
   have q41 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (pair X Y)) (@Cash.Proof.normAtom (Scale.R G) q7 q13) q40
   have q42 := @Cash.Proof.normAtom (Scale.R G) q7 (Pt.pair q17 q18)
   let q43 := Cash.Proof.pre (Pt.pair q17 q18) 1 Cash.Proof.eps
   have q44 := @Cash.Proof.cLeaf (Scale.R G) q7 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q45 := Cash.Proof.normNeg _ _ _ (Eq.trans (@npair_def G κ C V X Y) q42) q44
   let q46 := Cash.Proof.pre q13 1 q38
   have q47 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
   have q48 := Cash.Proof.normSub _ _ _ _ _ (Eq.trans q37 q41) q45 q47
   have q49 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q48 (@npair_eq G κ C V X Y)
   have q50 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q43) (@Eq.refl Bool true)
   have q51 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q46) (@Eq.refl Bool true)
   let q52 := Cash.Proof.leaf ⟨0, 2, 0⟩ q43
   let q53 := Cash.Proof.leaf ⟨2, 0, 0⟩ q46
   have q54 := Cash.Proof.mulL _ _ _ _ _ _ q50 q51 (@Cash.Proof.aj (Scale.R G) q7 q52 q53)
   have q55 := @Cash.Proof.cLeaf (Scale.R G) q7 q38 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q56 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q7 q38) rfl
   have q57 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat (Scale.R G) q7 2) (@Cash.Proof.normAtom (Scale.R G) q7 (pair X Y)) q56
   have q58 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom (Scale.R G) q7 (pair X X)) (@Cash.Proof.normAtom (Scale.R G) q7 (pair Y Y)) (@Cash.Proof.ajs _ _ _ _)
   let q59 := Cash.Proof.pre (pair X X) 1 Cash.Proof.eps
   have q60 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨0, 2, 0⟩ q38)
   let q61 := Cash.Proof.pre (pair Y Y) 1 Cash.Proof.eps
   let q62 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
   let q63 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ q38) (Cash.Proof.leaf ⟨1, 0, 0⟩ q59)
   have q64 := Cash.Proof.left1 _ _ _ _ _ q60 (@Cash.Proof.aj (Scale.R G) q7 q62 q63)
   have q65 := Cash.Proof.normSub _ _ _ _ _ q58 (Cash.Proof.normNeg _ _ _ q57 q55) q64
   let q66 := Cash.Proof.pre q9 2 Cash.Proof.eps
   have q67 := @Cash.Proof.cLeaf (Scale.R G) q7 q66 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q68 := Cash.Proof.leaf ⟨0, 1, 0⟩ q66
   have q69 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q68 q62) q63
   have q70 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs (Scale.R G) q7 q62 q68) q69
   have q71 := Cash.Proof.normSub _ _ _ _ _ q65 (Cash.Proof.normNeg _ _ _ q12 q67) q70
   have q72 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q71 (@d_sq_pair G κ C V X Y)
   have q73 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q66) rfl
   have q74 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q61) rfl
   have q75 := Cash.Proof.mulL _ _ _ _ _ _ q73 q74 (@Cash.Proof.aj _ _ _ _)
   have q76 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q38) rfl
   have q77 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q59) rfl
   have q78 := Cash.Proof.mulL _ _ _ _ _ _ q76 q77 (@Cash.Proof.aj _ _ _ _)
   have q79 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ q66) (Cash.Proof.leaf ⟨0, 1, 0⟩ q61)) (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ q38) (Cash.Proof.leaf ⟨0, 1, 0⟩ q59))
   have q80 := Cash.Proof.heqMul _ _ _ q72 (Cash.Proof.mulL _ _ _ _ _ _ q75 q78 q79)
   have q81 := Cash.Proof.preR q13 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q61)
   have q82 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q81 rfl
   let q83 := Cash.Proof.pre q13 1 q61
   let q84 := Cash.Proof.leaf ⟨0, 1, 0⟩ q83
   have q85 := Cash.Proof.mulL _ _ _ _ _ _ q15 q82 (@Cash.Proof.ajs (Scale.R G) q7 q36 q84)
   have q86 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q39 rfl
   have q87 := Cash.Proof.preR q13 _ _ _ 1 (@Cash.Proof.epsR (Scale.R G) q7 q59)
   have q88 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q87 rfl
   let q89 := Cash.Proof.pre q13 1 q59
   let q90 := Cash.Proof.leaf ⟨0, 1, 0⟩ q89
   have q91 := Cash.Proof.mulL _ _ _ _ _ _ q86 q88 (@Cash.Proof.aj (Scale.R G) q7 q53 q90)
   let q92 := Cash.Proof.node q84 q36
   have q93 := @Cash.Proof.ajs (Scale.R G) q7 q92 (Cash.Proof.node q53 q90)
   have q94 := Cash.Proof.heqMul _ _ _ q80 (Cash.Proof.mulL _ _ _ _ _ _ q85 q91 q93)
   have q95 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q46) rfl
   have q96 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q89) (@Eq.refl Bool true)
   let q97 := Cash.Proof.leaf ⟨0, 2, 0⟩ q46
   let q98 := Cash.Proof.leaf ⟨1, 0, 0⟩ q89
   have q99 := Cash.Proof.mulL _ _ _ _ _ _ q95 q96 (@Cash.Proof.aj (Scale.R G) q7 q97 q98)
   have q100 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q83) (@Eq.refl Bool true)
   have q101 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q28) (@Eq.refl Bool true)
   let q102 := Cash.Proof.leaf ⟨1, 0, 0⟩ q83
   have q103 := Cash.Proof.mulL _ _ _ _ _ _ q100 q101 (@Cash.Proof.aj (Scale.R G) q7 q102 q31)
   let q104 := Cash.Proof.node q102 q31
   have q105 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q97 q98) q104
   have q106 := Cash.Proof.heqMul _ _ _ q94 (Cash.Proof.mulL _ _ _ _ _ _ q99 q103 q105)
   have q107 := @Cash.Proof.cLeaf (Scale.R G) q7 q46 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q108 := @Cash.Proof.left1 (Scale.R G) _ q52 q53 q97 Cash.Proof.z q52 q107 (@Cash.Proof.azr (Scale.R G) q7 q52)
   have q109 := @Cash.Proof.right0 (Scale.R G) _ q97 q98 (Cash.Proof.node q52 q53) q52 (Cash.Proof.node q52 q98) q108 (@Cash.Proof.aj (Scale.R G) q7 q52 q98)
   have q110 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q52 q98) q104
   have q111 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q49 q54) q106 (Cash.Proof.right0 _ _ _ _ _ q109 q110)
   have q112 := @Cash.Proof.cLeaf (Scale.R G) q7 q43 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q113 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL (Scale.R G) q7 q43) (@Eq.refl Bool true)
   have q114 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q115 := Cash.Proof.leaf ⟨2, 0, 0⟩ q43
   have q116 := @Cash.Proof.normMul (Scale.R G) _ 2 (Pt.pair q17 q18) (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ q43) q115 (@Cash.Proof.normNat (Scale.R G) q7 2) q42 q113
   have q117 := @Cash.Proof.normAtom (Scale.R G) q7 (Pt.pair q17 q17)
   have q118 := @Cash.Proof.normAtom (Scale.R G) q7 (Pt.pair q18 q18)
   have q119 := Cash.Proof.normAdd _ _ _ _ _ q117 q118 (@Cash.Proof.aj _ _ _ _)
   let q120 := Cash.Proof.pre (Pt.pair q17 q17) 1 Cash.Proof.eps
   let q121 := Cash.Proof.leaf ⟨1, 0, 0⟩ q120
   let q122 := Cash.Proof.pre (Pt.pair q18 q18) 1 Cash.Proof.eps
   let q123 := Cash.Proof.leaf ⟨1, 0, 0⟩ q122
   have q124 := @Cash.Proof.ajs (Scale.R G) q7 (Cash.Proof.node q121 q123) q52
   have q125 := Cash.Proof.normSub _ _ _ _ _ q119 (Cash.Proof.normNeg _ _ _ q116 q112) q124
   have q126 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.powDouble _ _ q19 1 _ q30 (@Cash.Proof.normPowOne _ _ q19 _ (@Cash.Proof.normAtom _ _ q19)) q21) q24
   have q127 := Cash.Proof.normSub _ _ _ _ _ q125 q126 (@Cash.Proof.left0 _ _ q52 _ q35 _ _ (@Cash.Proof.aj _ _ q52 q35) (@Cash.Proof.aj _ _ _ _))
   have q128 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q127 (@Pt.d_sq_pair G (views C G) (unitView V) q17 q18)
   have q129 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q43) rfl
   have q130 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q23) rfl
   have q131 := @Cash.Proof.mulL (Scale.R G) _ q52 q35 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q115 q30 (Cash.Proof.node q115 q30) q129 q130 (@Cash.Proof.aj (Scale.R G) q7 q115 q30)
   have q132 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q120) (@Eq.refl Bool true)
   have q133 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q122) (@Eq.refl Bool true)
   let q134 := Cash.Proof.leaf ⟨0, 1, 0⟩ q120
   let q135 := Cash.Proof.leaf ⟨0, 1, 0⟩ q122
   have q136 := Cash.Proof.mulL _ _ _ _ _ _ q132 q133 (@Cash.Proof.aj (Scale.R G) q7 q134 q135)
   have q137 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q115 q30) (Cash.Proof.node q134 q135)
   have q138 := Cash.Proof.heqMul _ _ _ q128 (Cash.Proof.mulL _ _ _ _ _ _ q131 q136 q137)
   have q139 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q111 q138 (@Cash.Proof.both _ _ _ q104 _ _ _ _ _ (@Cash.Proof.both _ _ q52 q98 q115 q30 _ _ _ (@Cash.Proof.cLeaf _ _ q43 _ _ (@Eq.refl Bool true)) (@Cash.Proof.ajs _ _ q98 q30)
     (@Cash.Proof.azl _ _ _)) (@Cash.Proof.left0 _ _ q102 q31 _ _ _ (@Cash.Proof.aj _ _ q102 _) (@Cash.Proof.aj _ _ _ q31)) (@Cash.Proof.aj _ _ _ _))
   have q140 := @Cash.Rules.div_rule (Scale.R G) q7 (pair X X) q3
   have q141 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q87 rfl
   have q142 := @Cash.Proof.normMul (Scale.R G) _ (pair X X) q13 (Cash.Proof.leaf ⟨1, 0, 0⟩ q59) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 Cash.Proof.eps)) q98 (@Cash.Proof.normAtom (Scale.R G) q7 (pair X X)) (@Cash.Proof.normAtom
     (Scale.R G) q7 q13) q141
   have q143 := @Cash.Proof.cLeaf (Scale.R G) q7 q120 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q144 := @Cash.Proof.normNeg (Scale.R G) _ (npair X X) q121 q134 (Eq.trans (@npair_def G κ C V X X) q117) q143
   have q145 := @Cash.Proof.normSub (Scale.R G) _ (pair X X / q3) (npair X X) q98 q134 (Cash.Proof.node q98 q134) (Eq.trans q140 q142) q144 (@Cash.Proof.aj (Scale.R G) q7 q98 q134)
   have q146 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q145 (@npair_eq G κ C V X X)
   have q147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q89) rfl
   have q148 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q120) rfl
   have q149 := @Cash.Proof.mulL (Scale.R G) _ q98 q134 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q90 q121 (Cash.Proof.node q90 q121) q147 q148 (@Cash.Proof.aj (Scale.R G) q7 q90 q121)
   have q150 := @Cash.Rules.div_rule (Scale.R G) q7 (pair Y Y) q3
   have q151 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q81 rfl
   have q152 := @Cash.Proof.normMul (Scale.R G) _ (pair Y Y) q13 q62 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q13 1 Cash.Proof.eps)) q102 (@Cash.Proof.normAtom (Scale.R G) q7 (pair Y Y)) (@Cash.Proof.normAtom (Scale.R G) q7 q13) q151
   have q153 := @Cash.Proof.cLeaf (Scale.R G) q7 q122 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q154 := @Cash.Proof.normNeg (Scale.R G) _ (npair Y Y) q123 q135 (Eq.trans (@npair_def G κ C V Y Y) q118) q153
   have q155 := @Cash.Proof.normSub (Scale.R G) _ (pair Y Y / q3) (npair Y Y) q102 q135 (Cash.Proof.node q102 q135) (Eq.trans q150 q152) q154 (@Cash.Proof.aj (Scale.R G) q7 q102 q135)
   have q156 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ q155 (@npair_eq G κ C V Y Y)
   have q157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q83) rfl
   have q158 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q122) rfl
   have q159 := @Cash.Proof.mulL (Scale.R G) _ q102 q135 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q84 q123 (Cash.Proof.node q84 q123) q157 q158 (@Cash.Proof.aj (Scale.R G) q7 q84 q123)
   have q160 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q146 q149) (Cash.Proof.heqMul _ _ _ q156 q159) (@Cash.Proof.left1 _ _ q90 q121 _ _ _ (@Cash.Proof.right1 _ _ q84 q123 q121 _ _ (@Cash.Proof.aj _ _ q121 q123)
     (@Cash.Proof.aj _ _ q84 _)) (@Cash.Proof.aj _ _ q90 _))
   have q161 := @Cash.Proof.cLeaf (Scale.R G) q7 q89 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q162 := @Cash.Proof.left1 (Scale.R G) _ q30 q98 q90 Cash.Proof.z q30 q161 (@Cash.Proof.azr (Scale.R G) q7 q30)
   have q163 := @Cash.Proof.cLeaf (Scale.R G) q7 q83 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q164 := @Cash.Proof.cLeaf (Scale.R G) q7 q120 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q165 := @Cash.Proof.cLeaf (Scale.R G) q7 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q166 := @Cash.Proof.both (Scale.R G) _ q134 q135 q121 q123 Cash.Proof.z Cash.Proof.z Cash.Proof.z q164 q165 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q167 := @Cash.Proof.both (Scale.R G) _ q102 (Cash.Proof.node q134 q135) q84 (Cash.Proof.node q121 q123) Cash.Proof.z Cash.Proof.z Cash.Proof.z q163 q166 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q168 := Cash.Proof.left0 _ _ _ _ _ q167 (@Cash.Proof.azl (Scale.R G) q7 q31)
   have q169 := @Cash.Proof.both (Scale.R G) _ (Cash.Proof.node q30 q98) (Cash.Proof.node (Cash.Proof.node q102 (Cash.Proof.node q134 q135)) q31) q90 (Cash.Proof.node q84 (Cash.Proof.node q121 q123)) q30 q31
     (Cash.Proof.node q30 q31) q162 q168 (@Cash.Proof.aj (Scale.R G) q7 q30 q31)
   have q170 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q139 q160 q169
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q23) rfl
   have q172 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q28) rfl
   have q173 := @Cash.Proof.mulL (Scale.R G) _ q30 q31 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q35 q36 (Cash.Proof.node q35 q36) q171 q172 (@Cash.Proof.aj (Scale.R G) q7 q35 q36)
   have q174 := Cash.Proof.heqMul _ _ _ (Cash.Proof.heqMul _ _ _ q170 q173) (@Cash.Proof.mulL _ _ q35 q36 _ q30 q31 _ q130 q101 (@Cash.Proof.aj (Scale.R G) q7 q30 q31))
   have q175 := @Cash.Proof.cLeaf (Scale.R G) q7 q23 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q176 := Cash.Proof.both _ _ _ _ _ _ _ q175 q29 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q178 := fun (q34 : Cash.Proof.Holds Cash.Proof.Kind.gt (Cash.Proof.node q35 q36)) => Cash.Proof.hfalse (Cash.Proof.hadd _ _ _ _ _ q34 q174 q176)
   have q180 := @Cash.Proof.cLeaf (Scale.R G) q7 q46 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q181 := @Cash.Proof.left1 (Scale.R G) _ q115 q97 q53 Cash.Proof.z q115 q180 (@Cash.Proof.azr (Scale.R G) q7 q115)
   have q182 := @Cash.Proof.right0 (Scale.R G) _ q53 q90 (Cash.Proof.node q115 q97) q115 (Cash.Proof.node q115 q90) q181 (@Cash.Proof.aj (Scale.R G) q7 q115 q90)
   have q183 := @Cash.Proof.aj (Scale.R G) q7 (Cash.Proof.node q115 q90) q92
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q43) rfl
   have q185 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR (Scale.R G) q7 q46) rfl
   have q186 := @Cash.Proof.mulL (Scale.R G) _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q43) (Cash.Proof.leaf ⟨1, 0, 0⟩ q46) (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q115 q97 (Cash.Proof.node q115 q97) q184 q185 (@Cash.Proof.aj (Scale.R G) q7 q115 q97)
   have q187 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q49 q186) q94 (Cash.Proof.right0 _ _ _ _ _ q182 q183)
   have q188 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q187 q128 (@Cash.Proof.both _ _ _ q92 _ _ _ _ _ (@Cash.Proof.both _ _ q115 q90 q52 q35 _ _ _ q112 (@Cash.Proof.ajs _ _ q90 q35) (@Cash.Proof.azl _ _ _))
     (@Cash.Proof.left0 _ _ q84 q36 _ _ _ (@Cash.Proof.aj _ _ q84 _) (@Cash.Proof.aj _ _ _ q36)) (@Cash.Proof.aj _ _ _ _))
   have q189 := Cash.Proof.hadd _ _ _ _ _ q146 q156 (@Cash.Proof.left1 _ _ q98 q134 _ _ _ (@Cash.Proof.right1 _ _ q102 q135 q134 _ _ (@Cash.Proof.aj (Scale.R G) q7 q134 q135) (@Cash.Proof.aj _ _ q102 _)) (@Cash.Proof.aj _ _ q98 _))
   have q190 := @Cash.Proof.cLeaf (Scale.R G) q7 q89 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q191 := @Cash.Proof.left1 (Scale.R G) _ q35 q90 q98 Cash.Proof.z q35 q190 (@Cash.Proof.azr (Scale.R G) q7 q35)
   have q192 := @Cash.Proof.cLeaf (Scale.R G) q7 q83 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := Cash.Proof.both _ _ _ _ _ _ _ q143 q153 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q194 := @Cash.Proof.both (Scale.R G) _ q84 (Cash.Proof.node q121 q123) q102 (Cash.Proof.node q134 q135) Cash.Proof.z Cash.Proof.z Cash.Proof.z q192 q193 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q195 := Cash.Proof.left0 _ _ _ _ _ q194 (@Cash.Proof.azl (Scale.R G) q7 q36)
   have q196 := Cash.Proof.both _ _ _ _ _ _ _ q191 q195 (@Cash.Proof.aj (Scale.R G) q7 q35 q36)
   have q197 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q188 q189 q196
   have q198 := @Cash.Proof.cLeaf (Scale.R G) q7 q28 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q199 := Cash.Proof.both _ _ _ _ _ _ _ q24 q198 (@Cash.Proof.azl (Scale.R G) q7 Cash.Proof.z)
   have q201 := fun (q1 : ¬q2 = q4) => have q179 := (Or.resolve_left (Or.imp q26 q33 (Cash.Proof.neCases _ _ _ q1)) q178 :); have q200 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q179 q197 q199 :); (Cash.Proof.hfalse q200 :)
   exact Classical.byContradiction q201)
theorem nowe_zero : X.nowe Y 0 = X.over Y / V.volumeUnit := by
  rw [nowe, unitPt, unitPt, Arena.Obj.owe_zero_project, V.read_unitView]
theorem nowe_eq (x : G.R) : X.nowe Y x = X.owe Y x / V.volumeUnit := by
  rw [owe_eq_val, ← nowe_zero, nowe, nowe, unitPt_shift, Pt.owe_shift, zero_add, Scale.res_val]
theorem ntail_sq (x : G.R) : (X.ntail Y x)^2 = (X.tail Y x)^2 / V.volumeUnit := by
  rw [tail_eq_val, ←nd_sq, nd, unitPt_sup, unitPt_shift, Scale.res_val]
  rfl
theorem nd_zero : X.nd 0 = X.nnorm := by rw [nd, unitPt_zero]; rfl
theorem nnorm_sq : X.nnorm^2 = X.norm^2 / V.volumeUnit := by
  rw [← nd_zero, nd_sq, d_zero]

end Flag

end OAI.NumberTheory.RankCircuits.HX.Obj

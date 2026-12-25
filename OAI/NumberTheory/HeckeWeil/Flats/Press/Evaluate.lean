-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Meter

/-! The sign jobs on validated paths.

Prove correct reading (in particular, cable reads through live plugs agree with payload
tape), time bounds, dictionary reservation; `Point.result` gives verdict on a consistent
scratch.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

open scoped Circuit

namespace Index.Point

variable {c : Scale} {f : Format c} {k : Index f}
variable (x : k.Point) (key : Panel f → c.TaskKey) (ext : c.Exterior) (u : c.Scratch)
variable (see : x.files = k.stage.view u) (v : f.B)

local notation "w" => panel x.front v

/-- Incident cable. -/
def cable (p : f.Side) (i : f.X) : Cable f.D f.B f.X :=
  let e := arc x.front v p
  ((e.1, (w).turn p + i), e.2)

lemma feed_eq (b) (p : f.Side) (i) :
    x.row.graph.feed b (v, i) p = b (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [Frame.feed, cable, panel, arc, origin]
  · rfl

lemma size_eq (p : f.Side) (i) :
    (x.row.gate (v, i)).w p = x.row.width (x.cable v p i) := by
  rcases p with ⟨d, _ | _⟩
  · simp [cable, panel, arc, origin]; rfl
  · exact x.ok.1.good.2 (v, i) (d, true)

/-- Actual evaluation job inputs. -/
def data : Inbox c := (k.job key x.front v).input ext u

local notation "y" => x.data key ext u v

lemma access (n) (h : (w).on n) :
    (y) ((w).ports.number n) = fetch ext u (k.sources x.front v n) :=
  Ports.input _ (key w) _ _ _ ((w).live n |>.mpr h)

lemma letter (i : f.X) :
    (w).letter i y = x.front.1.lines.ext (air ext) (v, i) := by
  funext j
  cases h : socket x.front v (i.1, j) with
  | none =>
    unfold socket at h
    simp [Panel.letter, panel, Lines.ext, Lines.spot, socket, h]
  | some o =>
    obtain ⟨_, inp, shift⟩ := input_ok x.front v (i.1, j) o.1 o.2 h
    have on : (w).on (line (i.1, j)) := by simp [line, Panel.on, shift]
    have src : (y) ((w).ports.number (line (i.1, j))) = ext o.1 := by
      rw [x.access _ _ _ _ _ on, ← inp]
      exact outer_get ..
    unfold socket at h
    simp only [Panel.letter, shift, Option.elim_some, Lines.ext, Lines.spot, h,
      Option.map_some, air]
    unfold Panel.airBit; rw [src]

include see

lemma gate (i) : (w).gate k i y = x.row.gate (v, i) := by
  rw [Panel.gate, x.access _ _ _ _ main trivial]
  change k.s.gate (k.s.o.see (fetch ext u (inner _)) i) = k.s.gate (x.files.1 (v, i))
  rw [see, inner_get]; rfl

lemma start (p) (i) (j) :
    (w).start k i p y + j = x.off (arc x.front v p) ((w).turn p + i) j := by
  rw [off, ← x.offset, see, Panel.start, x.access _ _ _ _ (index p) trivial]
  have : fetch ext u (k.sources x.front v (index p)) =
      u (k.p.loc (arc x.front v p).1) := inner_get ..
  rw [this]; rfl

/-- Feed is exactly from payload tape. -/
lemma feed (i) :
    (w).feed k i y = x.row.graph.feed (x.payload.get u).val (v, i) := by
  funext p
  rw [Panel.feed, x.gate _ _ _ see, size_eq, Panel.strip, feed_eq, get]
  apply Ribbon.parse_eq
  intro j hj
  rw [x.start _ _ _ see, Panel.stripBit]
  have g := (x.part_valid (arc x.front v p) ((w).turn p + i) j hj).1
  rw [x.access _ _ _ _ (plug p _) g]
  exact congrFun (inner_get _ _ _) (x.loc (x.cable v p i) j).2

lemma lap (i) : (w).time k i y ≤ maxLap c := by
  rw [Panel.time, x.gate _ _ _ see]
  have h : (∑ p, (x.row.gate (v, i)).w p) ≤ f.loadCap := x.ok.1.load _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Panel.extTime (panel x.front v) i
   let q3 := probe c + q2
   let q4 := Finset.sum univ ((row x).gate (v, i)).w
   let q5 := q3 + q4
   have q6 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
   have q7 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   let q8 := Oom.V c.dp
   have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2048) (Int.negSucc 2047) rfl
   let q10 := Oom.L q3
   have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q12 := Oom.L q5
   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) rfl
   have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 2047) (Int.ofNat 2048) rfl
   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
   have q19 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q3))
   have q20 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1792)
   have q21 := Oom.fuse_both _ _ _ _ _ _ q20 q8 (Int.negSucc 2047) (Int.ofNat 256) (Int.negSucc 0) rfl
   let q22 := Oom.L (probe c)
   have q23 := Oom.fuse_cancel _ _ _ _ _ _ q21 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q24 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q25 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q26 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   let q27 := Oom.V c.M
   have q28 := Oom.fuse_right _ _ _ _ _ _ q25 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q26
   have q29 := Oom.fuse_cancel _ _ _ _ _ _ q28 q8 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q30 := Oom.fuse_both _ _ _ _ _ _ q29 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q31 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q31 q27 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q36 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q27 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q27 _ _ rfl) q34)
   have q37 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
   have q38 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q37)
   have q39 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q40 := Oom.fuse_both _ _ _ _ _ _ q39 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
   have q41 := Oom.fuse_pos _ _ _ _ _ _ q40 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q38
   have q42 := Oom.fuse_left _ _ _ _ _ _ q7 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q27 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
   have q45 := Oom.fuse_neg _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q41
   have q46 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q36 q45)
   have q47 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   let q49 := Oom.V (shield 1000000000000000000 * c.S)
   have q51 := fun (q48 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q49 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q49 q8 _ _ rfl) q48)
   have q52 := Oom.fuse_right _ _ _ _ _ _ q7 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q53 := Oom.fuse_left _ _ _ _ _ _ q52 q49 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q56 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
   have q57 := Oom.fuse_right _ _ _ _ _ _ q56 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q58 := Oom.fuse_left _ _ _ _ _ _ q57 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 q49 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   let q62 := Oom.V (shield 1000000000000000000 * c.dS)
   have q64 := fun (q61 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q62 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q62 _ _ _ rfl) q61)
   have q65 := Oom.fuse_right _ _ _ _ _ _ q7 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
   have q66 := Oom.fuse_left _ _ _ _ _ _ q65 q62 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q67 := Oom.fuse_cancel _ _ _ _ _ _ q66 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q68 := Oom.fuse_both _ _ _ _ _ _ q67 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q69 := Oom.fuse_right _ _ _ _ _ _ q56 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q70 := Oom.fuse_left _ _ _ _ _ _ q69 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q71 := Oom.fuse_cancel _ _ _ _ _ _ q70 q62 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q74 := Oom.V (shield 1000000000000000000 * c.R)
   have q76 := fun (q73 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q74 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q74 _ _ _ rfl) q73)
   have q77 := Oom.fuse_right _ _ _ _ _ _ q7 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
   have q78 := Oom.fuse_left _ _ _ _ _ _ q77 q74 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q81 := Oom.fuse_right _ _ _ _ _ _ q56 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q82 := Oom.fuse_left _ _ _ _ _ _ q81 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
   have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q74 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q86 := Oom.V (shield 1000000000000000000 * c.R0)
   have q88 := fun (q85 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q86 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q86 _ _ _ rfl) q85)
   have q89 := Oom.fuse_right _ _ _ _ _ _ q7 q27 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
   have q90 := Oom.fuse_left _ _ _ _ _ _ q89 q86 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q93 := Oom.fuse_right _ _ _ _ _ _ q56 q27 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q94 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
   have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 q86 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q98 := Oom.V (shield 1000000000000000000 * c.M)
   have q100 := fun (q97 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q98 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q98 _ _ _ rfl) q97)
   have q101 := Oom.fuse_right _ _ _ _ _ _ q7 q27 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
   have q102 := Oom.fuse_left _ _ _ _ _ _ q101 q98 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q103 := Oom.fuse_cancel _ _ _ _ _ _ q102 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q104 := Oom.fuse_both _ _ _ _ _ _ q103 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q105 := Oom.fuse_cancel _ _ _ _ _ _ q15 q27 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
   have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 q98 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q108 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q98 (Oom.dot (Int.negSucc 999999999999999999) q27 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000))
   have q109 := Oom.fuse_pos _ _ _ _ _ _ q107 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q108
   have q110 := Oom.fuse_neg _ _ _ _ _ _ q104 rfl rfl rfl false false q109
   have q111 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q100 q110)
   have q112 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q113 := Oom.fuse_both _ _ _ _ _ _ q112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q114 := Oom.fuse_pos _ _ _ _ _ _ q113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q111
   have q115 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl false false q114
   have q116 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q86 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q115
   have q117 := Oom.fuse_cancel _ _ _ _ _ _ q15 q27 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
   have q118 := Oom.fuse_cancel _ _ _ _ _ _ q117 q86 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q119 := Oom.fuse_both _ _ _ _ _ _ q118 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q120 := Oom.fuse_pos _ _ _ _ _ _ q119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q116)
   have q121 := Oom.fuse_neg _ _ _ _ _ _ q92 rfl rfl rfl false false q120
   have q122 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q88 q121)
   have q123 := Oom.fuse_cancel _ _ _ _ _ _ q117 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q124 := Oom.fuse_both _ _ _ _ _ _ q123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q125 := Oom.fuse_pos _ _ _ _ _ _ q124 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q122
   have q126 := Oom.fuse_neg _ _ _ _ _ _ q84 rfl rfl rfl false false q125
   have q127 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q74 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q126
   have q128 := Oom.fuse_cancel _ _ _ _ _ _ q15 q27 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
   have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q74 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q127)
   have q132 := Oom.fuse_neg _ _ _ _ _ _ q80 rfl rfl rfl false false q131
   have q133 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q76 q132)
   have q134 := Oom.fuse_cancel _ _ _ _ _ _ q128 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q135 := Oom.fuse_both _ _ _ _ _ _ q134 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q136 := Oom.fuse_pos _ _ _ _ _ _ q135 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q133
   have q137 := Oom.fuse_neg _ _ _ _ _ _ q72 rfl rfl rfl false false q136
   have q138 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q62 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q137
   have q139 := Oom.fuse_cancel _ _ _ _ _ _ q15 q27 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q140 := Oom.fuse_cancel _ _ _ _ _ _ q139 q62 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q141 := Oom.fuse_both _ _ _ _ _ _ q140 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q142 := Oom.fuse_pos _ _ _ _ _ _ q141 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q138)
   have q143 := Oom.fuse_neg _ _ _ _ _ _ q68 rfl rfl rfl false false q142
   have q144 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q64 q143)
   have q145 := Oom.fuse_cancel _ _ _ _ _ _ q139 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q146 := Oom.fuse_both _ _ _ _ _ _ q145 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q147 := Oom.fuse_pos _ _ _ _ _ _ q146 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q144
   have q148 := Oom.fuse_neg _ _ _ _ _ _ q60 rfl rfl rfl false false q147
   have q149 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q49 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _ (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
     (shield_eq 1000000000000000000)) q148
   have q150 := Oom.fuse_cancel _ _ _ _ _ _ q15 q27 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q49 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q153 := Oom.fuse_pos _ _ _ _ _ _ q152 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q149)
   have q154 := Oom.fuse_neg _ _ _ _ _ _ q55 rfl rfl rfl false false q153
   have q155 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q154)
   have q156 := Oom.fuse_pos _ _ _ _ _ _ q30 rfl rfl rfl true _ q47 q155
   have q157 := Oom.eq_le (probe c) _ (@Eq.refl ℕ (c.p ^ shield 256))
   have q158 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 256) (Int.negSucc 255) rfl
   let q159 := Oom.L (c.p ^ shield 256)
   have q160 := Oom.fuse_left _ _ _ _ _ _ q158 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q22 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q163 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 256)) _ (shield_eq 256) (@Eq.refl Bool true)
   have q164 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 256)
   have q165 := Oom.fuse_right _ _ _ _ _ _ q164 q8 (Int.ofNat 256) (Int.negSucc 0) rfl
   let q166 := Oom.L c.p
   have q167 := Oom.fuse_left _ _ _ _ _ _ q165 q166 (Int.ofNat 256) (Int.ofNat 1) rfl
   have q168 := Oom.fuse_cancel _ _ _ _ _ _ q167 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q169 := Oom.fuse_both _ _ _ _ _ _ q168 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q170 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
   have q171 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
   let q172 := Oom.L (2 ^ c.dp)
   have q173 := Oom.fuse_left _ _ _ _ _ _ q171 q172 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q174 := Oom.fuse_cancel _ _ _ _ _ _ q173 q166 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q175 := Oom.fuse_both _ _ _ _ _ _ q174 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q176 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q177 := Oom.fuse_cancel _ _ _ _ _ _ q176 q172 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q178 := Oom.fuse_both _ _ _ _ _ _ q177 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q179 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q172 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
   have q180 := Oom.fuse_pos _ _ _ _ _ _ q178 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q179
   have q181 := Oom.fuse_neg _ _ _ _ _ _ q175 rfl rfl rfl false false q180
   have q182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q166 (Oom.dot (Int.ofNat 1) q172 Oom.dotZ)))) _ q170 q181
   have q183 := Oom.fuse_cancel _ _ _ _ _ _ q176 q166 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q184 := Oom.fuse_both _ _ _ _ _ _ q183 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q185 := Oom.fuse_pos _ _ _ _ _ _ q184 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q182)
   have q186 := Oom.fuse_neg _ _ _ _ _ _ q169 rfl rfl rfl false false q185
   have q187 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256) (Int.ofNat 1)
   have q188 := Oom.fuse_right _ _ _ _ _ _ q187 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 255999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q8 (Int.negSucc 255) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q191 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q27 (Int.negSucc 255999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q193 := @Eq.refl ℤ (Int.negSucc 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q194 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q193
   have q195 := Oom.fuse_pos _ _ _ _ _ _ q194 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q196 := Oom.fuse_pos _ _ _ _ _ _ q190 rfl rfl rfl true _ q195 q155
   have q197 := Oom.fuse_cancel _ _ _ _ _ _ q158 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q198 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q199 := Oom.fuse_neg _ _ _ _ _ _ q198 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q196
   have q200 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q159 (Oom.dot (Int.ofNat 256) q166 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q159 Oom.dotZ))) _ q163 q186 q199
   have q201 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 255) (Int.ofNat 256) rfl
   have q202 := Oom.fuse_cancel _ _ _ _ _ _ q201 q159 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q203 := Oom.fuse_both _ _ _ _ _ _ q202 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q204 := Oom.fuse_pos _ _ _ _ _ _ q203 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q200)
   have q205 := Oom.fuse_neg _ _ _ _ _ _ q162 rfl rfl rfl false false q204
   have q206 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q159 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q157) q205
   have q207 := Oom.fuse_pos _ _ _ _ _ _ q24 rfl rfl rfl true _ q156 (Oom.FM.Forward.toHolds _ _ q206)
   have q208 := Oom.fuse_left _ _ _ _ _ _ q9 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q209 := Oom.fuse_cancel _ _ _ _ _ _ q208 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q210 := Oom.fuse_both _ _ _ _ _ _ q209 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q211 := Oom.fuse_neg _ _ _ _ _ _ q210 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q207
   have q212 := Oom.Laws.L_leRow _ _ (@Panel.ext_time_le c f (panel x.front v) i)
   have q213 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 2048)) _ (shield_eq 2048) (@Eq.refl Bool true)
   have q214 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2048)
   have q215 := Oom.fuse_right _ _ _ _ _ _ q214 q8 (Int.ofNat 2048) (Int.negSucc 0) rfl
   have q216 := Oom.fuse_left _ _ _ _ _ _ q215 q166 (Int.ofNat 2048) (Int.ofNat 1) rfl
   let q217 := Oom.L (c.p ^ shield 2048)
   have q218 := Oom.fuse_cancel _ _ _ _ _ _ q216 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q220 := Oom.fuse_neg _ _ _ _ _ _ q219 rfl rfl rfl false false q185
   have q221 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2048) (Int.ofNat 1)
   have q222 := Oom.fuse_right _ _ _ _ _ _ q221 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q223 := Oom.fuse_cancel _ _ _ _ _ _ q222 q8 (Int.negSucc 2047) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q225 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q27 (Int.negSucc 2047999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q227 := @Eq.refl ℤ (Int.negSucc 2048000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q228 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q227
   have q229 := Oom.fuse_pos _ _ _ _ _ _ q228 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q230 := Oom.fuse_pos _ _ _ _ _ _ q224 rfl rfl rfl true _ q229 q155
   have q231 := Oom.fuse_cancel _ _ _ _ _ _ q9 q217 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q232 := Oom.fuse_both _ _ _ _ _ _ q231 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q233 := Oom.fuse_neg _ _ _ _ _ _ q232 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q230
   have q234 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q217 (Oom.dot (Int.ofNat 2048) q166 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q217 Oom.dotZ))) _ q213 q220 q233
   have q235 := Oom.fuse_cancel _ _ _ _ _ _ q16 q217 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q236 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q237 := Oom.fuse_pos _ _ _ _ _ _ q236 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q234)
   have q238 := Oom.fuse_left _ _ _ _ _ _ q9 q217 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q239 := Oom.L q2
   have q240 := Oom.fuse_cancel _ _ _ _ _ _ q238 q239 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q242 := Oom.fuse_neg _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q237
   have q243 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q239 (Oom.dot (Int.ofNat 1) q217 Oom.dotZ)))) _ q212 q242
   have q244 := Oom.fuse_cancel _ _ _ _ _ _ q16 q239 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q246 := Oom.fuse_pos _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q243)
   have q247 := Oom.fuse_left _ _ _ _ _ _ q9 q239 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q250 := Oom.fuse_neg _ _ _ _ _ _ q249 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q246
   have q251 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot
     (Int.ofNat 1) q239 Oom.dotZ)))) _ q19 q211 q250
   have q252 := Oom.fuse_pos _ _ _ _ _ _ q18 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q251)
   have q253 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q252
   have q254 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 46) (Int.ofNat 1)
   have q255 := Oom.fuse_right _ _ _ _ _ _ q254 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 45999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q256 := Oom.fuse_cancel _ _ _ _ _ _ q255 q8 (Int.negSucc 45) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q257 := Oom.fuse_both _ _ _ _ _ _ q256 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q258 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q27 (Int.negSucc 45999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q260 := @Eq.refl ℤ (Int.negSucc 46000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q261 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q260
   have q262 := Oom.fuse_pos _ _ _ _ _ _ q261 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q263 := Oom.fuse_pos _ _ _ _ _ _ q257 rfl rfl rfl true _ q262 q155
   have q264 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2002) (Int.negSucc 2001) rfl
   let q265 := Oom.L (Format.loadCap f)
   have q266 := Oom.fuse_left _ _ _ _ _ _ q264 q265 (Int.ofNat 1) (Int.ofNat 1) rfl
   let q267 := Oom.L q4
   have q268 := Oom.fuse_cancel _ _ _ _ _ _ q266 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q269 := Oom.fuse_both _ _ _ _ _ _ q268 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q271 := c.p ^ shield 2001
   let q272 := Oom.L (f.progress * q271)
   let q273 := Oom.L q271
   let q274 := Oom.L f.progress
   have q277 := fun (q270 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q272 (Oom.dot (Int.ofNat 1) q273 (Oom.dot (Int.ofNat 1) q274 Oom.dotZ))))) (q275 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q272 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q271 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q272 _ _ _ (@Oom.Order.step _ _ q274 q273 _ _ rfl) rfl) q270) q275
   have q278 := Oom.fuse_left _ _ _ _ _ _ q264 q274 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q279 := Oom.fuse_left _ _ _ _ _ _ q278 q273 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q272 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q282 := Oom.fuse_both _ _ _ _ _ _ q15 q8 (Int.negSucc 2001) (Int.ofNat 2001) (Int.negSucc 0) rfl
   have q283 := Oom.fuse_left _ _ _ _ _ _ q282 q274 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q273 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q285 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q286 := Oom.fuse_left _ _ _ _ _ _ q171 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q287 := Oom.fuse_cancel _ _ _ _ _ _ q286 q274 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q288 := Oom.fuse_both _ _ _ _ _ _ q287 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q289 := Oom.fuse_neg _ _ _ _ _ _ q288 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q185
   have q290 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q274 (Oom.dot (Int.ofNat 1) q166 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q289
   have q291 := Oom.fuse_cancel _ _ _ _ _ _ q176 q274 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q292 := Oom.fuse_both _ _ _ _ _ _ q291 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q293 := Oom.fuse_pos _ _ _ _ _ _ q292 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q290)
   have q294 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ q271) _ (shield_eq 2001) (@Eq.refl Bool true)
   have q295 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2001)
   have q296 := Oom.fuse_right _ _ _ _ _ _ q295 q8 (Int.ofNat 2001) (Int.negSucc 0) rfl
   have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q166 (Int.ofNat 2001) (Int.ofNat 1) rfl
   have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q273 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q300 := Oom.fuse_neg _ _ _ _ _ _ q299 rfl rfl rfl false false q185
   have q301 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001) (Int.ofNat 1)
   have q302 := Oom.fuse_right _ _ _ _ _ _ q301 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q303 := Oom.fuse_cancel _ _ _ _ _ _ q302 q8 (Int.negSucc 2000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q304 := Oom.fuse_both _ _ _ _ _ _ q303 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q305 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q27 (Int.negSucc 2000999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q307 := @Eq.refl ℤ (Int.negSucc 2001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q308 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q307
   have q309 := Oom.fuse_pos _ _ _ _ _ _ q308 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q310 := Oom.fuse_pos _ _ _ _ _ _ q304 rfl rfl rfl true _ q309 q155
   have q311 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 2001) (Int.negSucc 2000) rfl
   have q312 := Oom.fuse_cancel _ _ _ _ _ _ q311 q273 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q313 := Oom.fuse_both _ _ _ _ _ _ q312 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q314 := Oom.fuse_neg _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q310
   have q315 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q273 (Oom.dot (Int.ofNat 2001) q166 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
     (Int.negSucc 0) q273 Oom.dotZ))) _ q294 q300 q314
   have q316 := Oom.fuse_pos _ _ _ _ _ _ q285 rfl rfl rfl true _ q293 (Oom.FM.Forward.toHolds _ _ q315)
   have q317 := Oom.fuse_neg _ _ _ _ _ _ q281 rfl rfl rfl false false q316
   have q318 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002) (Int.ofNat 1)
   have q319 := Oom.fuse_right _ _ _ _ _ _ q318 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q320 := Oom.fuse_cancel _ _ _ _ _ _ q319 q8 (Int.negSucc 2001) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q321 := Oom.fuse_both _ _ _ _ _ _ q320 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q322 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
   have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q27 (Int.negSucc 2001999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q324 := @Eq.refl ℤ (Int.negSucc 2002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
   have q325 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q324
   have q326 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q327 := Oom.fuse_pos _ _ _ _ _ _ q321 rfl rfl rfl true _ q326 q155
   have q328 := Oom.fuse_cancel _ _ _ _ _ _ q264 q272 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q329 := Oom.fuse_both _ _ _ _ _ _ q328 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q330 := Oom.fuse_neg _ _ _ _ _ _ q329 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q327
   have q331 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q277 q317 q330)
   have q332 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 2001) (Int.ofNat 2002) rfl
   have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 q272 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q335 := Oom.fuse_pos _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q331
   have q336 := Oom.fuse_left _ _ _ _ _ _ q264 q272 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q337 := Oom.fuse_cancel _ _ _ _ _ _ q336 q265 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q338 := Oom.fuse_both _ _ _ _ _ _ q337 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q339 := Oom.fuse_neg _ _ _ _ _ _ q338 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q335
   have q340 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q265 (Oom.dot (Int.ofNat 1) q272 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q339
   have q341 := Oom.fuse_cancel _ _ _ _ _ _ q332 q265 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q343 := Oom.fuse_pos _ _ _ _ _ _ q342 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q340)
   have q344 := Oom.fuse_neg _ _ _ _ _ _ q269 rfl rfl rfl false false q343
   have q345 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot (Int.ofNat 1) q265 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ h) q344
   have q346 := Oom.fuse_both _ _ _ _ _ _ q15 q8 (Int.negSucc 2047) (Int.ofNat 2002) (Int.negSucc 45) rfl
   have q347 := Oom.fuse_cancel _ _ _ _ _ _ q346 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q348 := Oom.fuse_both _ _ _ _ _ _ q347 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
   have q349 := Oom.fuse_pos _ _ _ _ _ _ q348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q263 (Oom.FM.Forward.toHolds _ _ q345)
   have q350 := Oom.fuse_left _ _ _ _ _ _ q9 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q351 := Oom.fuse_cancel _ _ _ _ _ _ q350 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q352 := Oom.fuse_both _ _ _ _ _ _ q351 Oom.dotU (Int.ofNat 1) (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
   have q353 := Oom.fuse_neg _ _ _ _ _ _ q352 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q349
   have q354 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
   have q355 := Oom.fuse_both _ _ _ _ _ _ q354 q8 (Int.ofNat 2048) (Int.negSucc 2999) (Int.negSucc 475) rfl
   have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
   have q358 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 476) (Int.ofNat 1)
   have q359 := Oom.fuse_right _ _ _ _ _ _ q358 q27 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
     (Int.negSucc 475999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
   have q360 := Oom.fuse_cancel _ _ _ _ _ _ q359 q8 (Int.negSucc 475) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
   have q362 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 476000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
     (Int.ofNat 475999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
   have q363 := Oom.fuse_cancel _ _ _ _ _ _ q362 q27 (Int.negSucc 475999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
   have q364 := @Eq.refl ℤ (Int.negSucc 475999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
   have q365 := Oom.fuse_both _ _ _ _ _ _ q363 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q364
   have q366 := Oom.fuse_pos _ _ _ _ _ _ q365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q46
   have q367 := Oom.fuse_pos _ _ _ _ _ _ q361 rfl rfl rfl true _ q366 q155
   let q369 := Oom.L (maxLap c)
   have q372 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 2999) (Int.ofNat 3000) rfl
   have q373 := Oom.fuse_left _ _ _ _ _ _ q372 q369 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q12 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q377 := Oom.L (c.p ^ shield 3000)
   have q378 := Oom.eq_le _ (maxLap c) (@Eq.refl ℕ (c.p ^ shield 3000))
   have q380 := fun (q376 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q369 (Oom.dot (Int.negSucc 0) q377 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q378 (@Oom.Order.restore _ _ _ _
     (@Oom.Order.step _ _ q377 q369 _ _ rfl) q376)
   have q381 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 3000)) _ (shield_eq 3000) (@Eq.refl Bool true)
   have q382 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 3000)
   have q383 := Oom.fuse_right _ _ _ _ _ _ q382 q8 (Int.negSucc 2999) (Int.ofNat 1) rfl
   have q384 := Oom.fuse_left _ _ _ _ _ _ q383 q166 (Int.negSucc 2999) (Int.negSucc 0) rfl
   have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q377 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q389 := fun (q387 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q166 (Oom.dot (Int.negSucc 0) q172 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.p_eq c)))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q172 q166 _ _ rfl) q387)
   have q390 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q391 := Oom.fuse_left _ _ _ _ _ _ q390 q172 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 q166 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q394 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
   have q395 := Oom.fuse_cancel _ _ _ _ _ _ q394 q172 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q396 := Oom.fuse_both _ _ _ _ _ _ q395 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q397 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q172 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
   have q398 := Oom.fuse_pos _ _ _ _ _ _ q396 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q397
   have q399 := Oom.fuse_neg _ _ _ _ _ _ q393 rfl rfl rfl false false q398
   have q400 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q389 q399)
   have q401 := Oom.fuse_cancel _ _ _ _ _ _ q394 q166 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q402 := Oom.fuse_both _ _ _ _ _ _ q401 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q403 := Oom.fuse_pos _ _ _ _ _ _ q402 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q400
   have q404 := Oom.fuse_neg _ _ _ _ _ _ q386 rfl rfl rfl false false q403
   have q405 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q377 (Oom.dot (Int.negSucc 2999) q166 Oom.dotZ)))) _ q381 q404
   have q406 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 3000) (Int.negSucc 2999) rfl
   have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q377 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q409 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q405)
   have q410 := Oom.fuse_left _ _ _ _ _ _ q372 q377 (Int.negSucc 0) (Int.negSucc 0) rfl
   have q411 := Oom.fuse_cancel _ _ _ _ _ _ q410 q369 (Int.ofNat 1) (Int.ofNat 1) rfl
   have q412 := Oom.fuse_both _ _ _ _ _ _ q411 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q413 := Oom.fuse_neg _ _ _ _ _ _ q412 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q409
   have q414 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q380 q413)
   have q415 := Oom.fuse_cancel _ _ _ _ _ _ q406 q369 (Int.negSucc 0) (Int.ofNat 1) rfl
   have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q417 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q414
   have q418 := Oom.fuse_neg _ _ _ _ _ _ q375 rfl rfl rfl true true q417
   have q422 := fun (q1 : Nat.lt (maxLap c) q5) => have q371 := (fun (q368 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot (Int.negSucc 0) q369 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1)
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q369 q12 _ _ rfl) q368) :); have q419 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q371 q418) :);
     have q420 := (Oom.fuse_pos _ _ _ _ _ _ q357 rfl rfl rfl false _ q367 q419 :); (Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)))) (Oom.Miss false
                                                                                      (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q267 Oom.dotZ)))) _ q6 q253 q353 q420 :)
   exact Nat.le_of_not_gt q422)

/-- Cable reads on a side, summed over lanes, fit in plug allowance. -/
lemma per_side (p) : (∑ i, ((w).gate k i y).w p) ≤ ((w).want p).val * c.q := by
  calc
    _ = claim x.front (arc x.front v p) := by
      rw [← x.bits_sum]
      apply Fintype.sum_equiv (Equiv.addLeft ((w).turn p))
      intro i
      rw [x.gate _ _ _ see, size_eq, x.bits_eq]; rfl
    _ ≤ _ := by
      change _ ≤ (chunks x.front (arc x.front v p)).val * _
      rw [x.chunks_eq]
      exact ((Nat.div_lt_iff_lt_mul (by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                         let q3 := Oom.V c.dp
                                         have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 9999999999999999979) (Int.negSucc 9999999999999999979) rfl
                                         have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                         let q8 := Oom.V (shield 1000000000000000000 * c.S)
                                         have q10 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q8 q3 _ _ rfl) q7)
                                         have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                         have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q14 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                         have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                         have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                         have q17 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                                         let q21 := Oom.V (shield 1000000000000000000 * c.dS)
                                         have q23 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) q20)
                                         let q25 := Oom.V (shield 1000000000000000000 * c.R)
                                         have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q25 _ _ _ rfl) q24)
                                         let q29 := Oom.V (shield 1000000000000000000 * c.R0)
                                         have q31 := fun (q28 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q29 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q29 _ _ _ rfl) q28)
                                         have q32 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         let q35 := Oom.V (shield 1000000000000000000 * c.M)
                                         have q37 := fun (q34 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q35 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q35 _ _ _ rfl) q34)
                                         have q38 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q39 := Oom.fuse_both _ _ _ _ _ _ q38 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                         have q42 := fun (q40 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) =>
                                           Oom.Laws.V_le _ _ (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q40)
                                         have q43 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                         have q44 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q43)
                                         have q45 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                         have q47 := Oom.fuse_pos _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q44
                                         have q48 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q49 := Oom.fuse_cancel _ _ _ _ _ _ q48 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q50 := Oom.fuse_both _ _ _ _ _ _ q49 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                         have q51 := Oom.fuse_neg _ _ _ _ _ _ q50 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q47
                                         have q52 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q42 q51)
                                         have q53 := Oom.fuse_pos _ _ _ _ _ _ q39 rfl rfl rfl true _ Oom.miss_zero q52
                                         have q54 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q55 := Oom.fuse_cancel _ _ _ _ _ _ q54 q35 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q56 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                         have q57 := Oom.fuse_both _ _ _ _ _ _ q55 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q56
                                         have q58 := Oom.fuse_neg _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q53
                                         have q59 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q35 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q58
                                         have q60 := Oom.fuse_cancel _ _ _ _ _ _ q2 q35 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q62 := Oom.fuse_pos _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q59)
                                         have q63 := Oom.fuse_left _ _ _ _ _ _ q11 q35 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q56
                                         have q66 := Oom.fuse_neg _ _ _ _ _ _ q65 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q62
                                         have q67 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q37 q66)
                                         have q68 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero q67
                                         have q69 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q29 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q71 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                         have q72 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q71
                                         have q73 := Oom.fuse_neg _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q68
                                         have q74 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q29 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q73
                                         have q75 := Oom.fuse_cancel _ _ _ _ _ _ q2 q29 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q77 := Oom.fuse_pos _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q74)
                                         have q78 := Oom.fuse_left _ _ _ _ _ _ q11 q29 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q71
                                         have q81 := Oom.fuse_neg _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q77
                                         have q82 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q31 q81)
                                         have q83 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 0) rfl
                                         have q85 := Oom.fuse_pos _ _ _ _ _ _ q84 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q82
                                         have q86 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q88 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                         have q89 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q88
                                         have q90 := Oom.fuse_neg _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q85
                                         have q91 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q90
                                         have q92 := Oom.fuse_cancel _ _ _ _ _ _ q2 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q94 := Oom.fuse_pos _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q91)
                                         have q95 := Oom.fuse_left _ _ _ _ _ _ q11 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q88
                                         have q98 := Oom.fuse_neg _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q94
                                         have q99 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q98)
                                         have q100 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q102 := Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q99
                                         have q103 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                         have q104 := Oom.fuse_cancel _ _ _ _ _ _ q103 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q105 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                         have q106 := Oom.fuse_both _ _ _ _ _ _ q104 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q105
                                         have q107 := Oom.fuse_neg _ _ _ _ _ _ q106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q102
                                         have q108 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q107
                                         have q109 := Oom.fuse_cancel _ _ _ _ _ _ q2 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q111 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q108)
                                         have q112 := Oom.fuse_left _ _ _ _ _ _ q11 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q105
                                         have q115 := Oom.fuse_neg _ _ _ _ _ _ q114 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q111
                                         have q116 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q115)
                                         have q117 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q119 := Oom.fuse_pos _ _ _ _ _ _ q118 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q116
                                         have q120 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q119
                                         have q121 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q120
                                         have q122 := Oom.fuse_cancel _ _ _ _ _ _ q2 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                           (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                         have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q121)
                                         have q125 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q124
                                         have q126 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q125)
                                         have q127 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                           (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                         have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q3 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q129 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                         have q130 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.negSucc 0) q129
                                         have q131 := Oom.fuse_pos _ _ _ _ _ _ q130 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q126
                                         have q135 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999999999999999979) (Int.ofNat 9999999999999999980) rfl
                                         have q136 := Oom.fuse_left _ _ _ _ _ _ q135 (Oom.L c.q) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q137 := Oom.fuse_cancel _ _ _ _ _ _ q136 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         let q140 := Oom.L (c.H / c.p ^ 20)
                                         have q142 := fun (q139 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.q) (Oom.dot (Int.negSucc 0) q140 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                           (Oom.eq_bwd _ _ (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q140 _ _ _ rfl) q139)
                                         have q143 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                         have q144 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q143)
                                         have q145 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q143)
                                         have q146 := Oom.Laws.L_div_exact _ _ _ rfl q144 (Binary.pow 20 q145)
                                         let q147 := Oom.L (c.p ^ 20)
                                         have q148 := Oom.fuse_left _ _ _ _ _ _ q135 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                         have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q140 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q152 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999999) (Int.negSucc 19) rfl
                                         have q153 := Oom.fuse_left _ _ _ _ _ _ q152 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q156 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                         have q157 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                         have q158 := Oom.fuse_right _ _ _ _ _ _ q157 q3 (Int.ofNat 20) (Int.negSucc 0) rfl
                                         let q159 := Oom.L c.p
                                         have q160 := Oom.fuse_left _ _ _ _ _ _ q158 q159 (Int.ofNat 20) (Int.ofNat 1) rfl
                                         have q161 := Oom.fuse_cancel _ _ _ _ _ _ q160 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q162 := Oom.fuse_both _ _ _ _ _ _ q161 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q163 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                         have q164 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                         let q165 := Oom.L (2 ^ c.dp)
                                         have q166 := Oom.fuse_left _ _ _ _ _ _ q164 q165 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q167 := Oom.fuse_cancel _ _ _ _ _ _ q166 q159 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q168 := Oom.fuse_both _ _ _ _ _ _ q167 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q169 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q165 (Int.ofNat 1) (Int.negSucc 0) rfl
                                         have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q172 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q165 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                         have q173 := Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q172
                                         have q174 := Oom.fuse_neg _ _ _ _ _ _ q168 rfl rfl rfl false false q173
                                         have q175 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q159 (Oom.dot (Int.ofNat 1) q165 Oom.dotZ)))) _ q163 q174
                                         have q176 := Oom.fuse_cancel _ _ _ _ _ _ q169 q159 (Int.ofNat 1) (Int.negSucc 0) rfl
                                         have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q178 := Oom.fuse_pos _ _ _ _ _ _ q177 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q175)
                                         have q179 := Oom.fuse_neg _ _ _ _ _ _ q162 rfl rfl rfl false false q178
                                         have q180 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                         have q181 := Oom.fuse_cancel _ _ _ _ _ _ q180 q3 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q182 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                         have q183 := Oom.fuse_both _ _ _ _ _ _ q181 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                           (Int.negSucc 0) q182
                                         have q184 := Oom.fuse_pos _ _ _ _ _ _ q183 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q126
                                         have q185 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 20) (Int.negSucc 19) rfl
                                         have q186 := Oom.fuse_cancel _ _ _ _ _ _ q185 q147 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q187 := Oom.fuse_both _ _ _ _ _ _ q186 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                         have q188 := Oom.fuse_neg _ _ _ _ _ _ q187 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q184
                                         let q189 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 Oom.dotZ)
                                         have q190 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q147 (Oom.dot (Int.ofNat 20) q159 Oom.dotZ)))) (Oom.Miss false q189) _ q156 q179 q188
                                         have q191 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 19) (Int.ofNat 20) rfl
                                         have q192 := Oom.fuse_cancel _ _ _ _ _ _ q191 q147 (Int.ofNat 1) (Int.negSucc 0) rfl
                                         have q193 := Oom.fuse_both _ _ _ _ _ _ q192 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q194 := Oom.fuse_pos _ _ _ _ _ _ q193 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q190)
                                         let q196 := Oom.L (2 ^ c.dH)
                                         have q198 := fun (q195 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q196 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                                           (Oom.eq_bwd _ _ (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q196 _ _ _ rfl) q195)
                                         have q199 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999999999999999999) (Int.ofNat 10000000000000000000) rfl
                                         have q200 := Oom.fuse_left _ _ _ _ _ _ q199 q196 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q201 := Oom.fuse_cancel _ _ _ _ _ _ q200 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q202 := Oom.fuse_both _ _ _ _ _ _ q201 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         let q204 := Oom.V (10 * c.dJ)
                                         have q206 := fun (q203 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dH) (Oom.dot (Int.negSucc 0) q204 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _
                                           (Oom.eq_bwd _ _ (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q204 _ _ _ rfl) q203)
                                         have q207 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                         have q208 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                         have q209 := Oom.fuse_right _ _ _ _ _ _ q208 q3 (Int.negSucc 9999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                         have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.V c.dJ) (Int.negSucc 9) (Int.negSucc 0) rfl
                                         have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 q204 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         let q214 := Oom.V (shield 1000000000000000000 * c.dp)
                                         have q216 := fun (q213 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q214 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                           (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q214 _ _ _ rfl) q213)
                                         have q217 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                         have q218 := Oom.fuse_left _ _ _ _ _ _ q217 q214 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q219 := Oom.fuse_cancel _ _ _ _ _ _ q218 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q220 := Oom.fuse_both _ _ _ _ _ _ q219 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q221 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                         have q222 := Oom.fuse_cancel _ _ _ _ _ _ q221 q214 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q223 := Oom.fuse_both _ _ _ _ _ _ q222 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q224 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q214 (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                                           (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                         have q225 := Oom.fuse_pos _ _ _ _ _ _ q223 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q224
                                         have q226 := Oom.fuse_neg _ _ _ _ _ _ q220 rfl rfl rfl false false q225
                                         have q227 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q216 q226)
                                         have q228 := Oom.fuse_cancel _ _ _ _ _ _ q221 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q229 := Oom.fuse_both _ _ _ _ _ _ q228 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q230 := Oom.fuse_pos _ _ _ _ _ _ q229 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q227
                                         have q231 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q230
                                         have q232 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q204 (Oom.dot (Int.negSucc 9) (Oom.V c.dJ) Oom.dotZ)))) _ q207 q231
                                         have q233 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 10000000000000000000) (Int.negSucc 9999999999999999999) rfl
                                         have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q204 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q236 := Oom.fuse_pos _ _ _ _ _ _ q235 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q232)
                                         have q237 := Oom.fuse_left _ _ _ _ _ _ q199 q204 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 (Oom.V c.dH) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q240 := Oom.fuse_neg _ _ _ _ _ _ q239 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q236
                                         have q241 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q206 q240)
                                         have q242 := Oom.fuse_cancel _ _ _ _ _ _ q233 (Oom.V c.dH) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q243 := Oom.fuse_both _ _ _ _ _ _ q242 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q244 := Oom.fuse_pos _ _ _ _ _ _ q243 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q241
                                         have q245 := Oom.fuse_left _ _ _ _ _ _ q199 (Oom.V c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q246 := Oom.fuse_cancel _ _ _ _ _ _ q245 q196 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q247 := Oom.fuse_both _ _ _ _ _ _ q246 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q248 := Oom.fuse_neg _ _ _ _ _ _ q247 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q244
                                         have q249 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q196 (Oom.dot (Int.negSucc 0) (Oom.V c.dH) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                                           (@Eq.refl ℕ (2 ^ c.dH))) q248
                                         have q250 := Oom.fuse_cancel _ _ _ _ _ _ q233 q196 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q251 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q252 := Oom.fuse_pos _ _ _ _ _ _ q251 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q249)
                                         have q253 := Oom.fuse_neg _ _ _ _ _ _ q202 rfl rfl rfl false false q252
                                         have q254 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q198 q253)
                                         have q255 := Oom.fuse_pos _ _ _ _ _ _ q155 rfl rfl rfl true _ q194 q254
                                         have q256 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q255
                                         have q257 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                         have q258 := Oom.fuse_right _ _ _ _ _ _ q157 q3 (Int.negSucc 19) (Int.ofNat 1) rfl
                                         have q259 := Oom.fuse_left _ _ _ _ _ _ q258 q159 (Int.negSucc 19) (Int.negSucc 0) rfl
                                         have q260 := Oom.fuse_cancel _ _ _ _ _ _ q259 q147 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q261 := Oom.fuse_both _ _ _ _ _ _ q260 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q264 := fun (q262 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q159 (Oom.dot (Int.negSucc 0) q165 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                           (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q165 q159 _ _ rfl) q262)
                                         have q265 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q266 := Oom.fuse_left _ _ _ _ _ _ q265 q165 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 q159 (Int.ofNat 1) (Int.ofNat 1) rfl
                                         have q268 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q269 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                                         have q270 := Oom.fuse_cancel _ _ _ _ _ _ q269 q165 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q271 := Oom.fuse_both _ _ _ _ _ _ q270 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q272 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q165 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                         have q273 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q272
                                         have q274 := Oom.fuse_neg _ _ _ _ _ _ q268 rfl rfl rfl false false q273
                                         have q275 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q264 q274)
                                         have q276 := Oom.fuse_cancel _ _ _ _ _ _ q269 q159 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                         have q278 := Oom.fuse_pos _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q275
                                         have q279 := Oom.fuse_neg _ _ _ _ _ _ q261 rfl rfl rfl false false q278
                                         have q280 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q147 (Oom.dot (Int.negSucc 19) q159 Oom.dotZ)))) _ q257 q279
                                         have q281 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 19) (Int.negSucc 19) rfl
                                         have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q147 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                         have q284 := Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q126
                                         have q285 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q284 (Oom.FM.Forward.toHolds _ _ q280)
                                         have q286 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 9999999999999999979) q3 Oom.dotZ)))) _ q285
                                         have q287 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q140 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q147 Oom.dotZ)))))
                                           (Oom.Miss false q189) _ q146 q256 q286
                                         have q288 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 9999999999999999980) (Int.negSucc 9999999999999999979) rfl
                                         have q289 := Oom.fuse_cancel _ _ _ _ _ _ q288 q140 (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q287)
                                         have q292 := Oom.fuse_left _ _ _ _ _ _ q135 q140 (Int.negSucc 0) (Int.negSucc 0) rfl
                                         have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 (Oom.L c.q) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                         have q296 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q142 q295)
                                         have q297 := Oom.fuse_cancel _ _ _ _ _ _ q288 (Oom.L c.q) (Int.negSucc 0) (Int.ofNat 1) rfl
                                         have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                         have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q296
                                         have q300 := Oom.fuse_neg _ _ _ _ _ _ q138 rfl rfl rfl false false q299
                                         have q303 := fun (q1 : Nat.le c.q 0) => have q134 := (fun (q132 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L c.q) Oom.dotZ)))) =>
                                           Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q132) :); have q301 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q134 q300) :);
                                           have q302 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ q131 q301 :); (Oom.Laws.L_zeroRow _ rfl q302 :)
                                         exact Nat.lt_of_not_ge q303))).mp (Nat.lt_succ_self _)).le

set_option maxHeartbeats 4000000 in
/-- Also charge metadata and exterior; covered by arity × q. -/
lemma total_time :
    (∑ i, (w).time k i y) ≤ 8 * ((w).ports.size.val + 1) * c.q := by
  rw [mul_assoc]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide))
  unfold Panel.time
  rw [sum_add_distrib, sum_add_distrib, Panel.ext_time_sum, Panel.arity, add_mul, add_mul]
  exact add_le_add (add_le_add (by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := 1 + Fintype.card (f.D.ty × Bool)
                                    let q3 := q2 * c.q
                                    have q4 := @Nat.instNeZeroSucc 1
                                    have q5 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                                    let q6 := Oom.V c.dp
                                    have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 1743) (Int.ofNat 1744) rfl
                                    let q8 := Oom.V c.dJ
                                    have q9 := Oom.fuse_right _ _ _ _ _ _ q7 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    let q10 := Oom.L (Nat.card (Vec f.n × Vec (lo c)) * peak fun (x : Vec f.n × Vec (lo c)) => probe c)
                                    have q11 := Oom.fuse_left _ _ _ _ _ _ q9 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    let q12 := Oom.L (∑ x : Vec f.n × Vec (lo c), probe c)
                                    have q13 := Oom.fuse_cancel _ _ _ _ _ _ q11 q12 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q15 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                                    have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1744) (Int.negSucc 1743) rfl
                                    have q17 := Oom.fuse_cancel _ _ _ _ _ _ q16 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q10 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    let q21 := Oom.L (peak fun (x : Vec f.n × Vec (lo c)) => probe c)
                                    let q22 := Oom.L (Nat.card (Vec f.n × Vec (lo c)))
                                    have q25 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.ofNat 1) q22 Oom.dotZ))))) (q23 : Oom.Miss false (Oom.dot
                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q10 _ _ _
                                      (@Oom.Order.step _ _ q22 q21 _ _ rfl) rfl) q20) q23
                                    have q26 := Oom.fuse_left _ _ _ _ _ _ q9 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q27 := Oom.fuse_left _ _ _ _ _ _ q26 q21 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                    have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q10 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q30 := Oom.fuse_both _ _ _ _ _ _ q15 q6 (Int.ofNat 1744) (Int.ofNat 256) (Int.ofNat 2000) rfl
                                    have q31 := Oom.fuse_left _ _ _ _ _ _ q30 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                    have q32 := Oom.fuse_left _ _ _ _ _ _ q31 q22 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q21 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q35 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 2000) (Int.negSucc 1999) rfl
                                    have q36 := Oom.fuse_cancel _ _ _ _ _ _ q35 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q22 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q39 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 1999) (Int.ofNat 2000) rfl
                                    have q40 := Oom.fuse_right _ _ _ _ _ _ q39 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    let q41 := Oom.L (Nat.card (Vec f.n) * Nat.card (Vec (lo c)))
                                    have q42 := Oom.fuse_left _ _ _ _ _ _ q40 q41 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q43 := Oom.fuse_cancel _ _ _ _ _ _ q42 q22 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q44 := Oom.fuse_both _ _ _ _ _ _ q43 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    let q46 := Oom.L (Nat.card (Vec (lo c)))
                                    let q47 := Oom.L (Nat.card (Vec f.n))
                                    have q50 := fun (q45 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 (Oom.dot (Int.ofNat 1) q46 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ))))) (q48 : Oom.Miss false (Oom.dot
                                      (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q41 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q41 _ _ _
                                      (@Oom.Order.step _ _ q47 q46 _ _ rfl) rfl) q45) q48
                                    have q51 := Oom.fuse_left _ _ _ _ _ _ q40 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q46 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                                    have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q41 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q55 := Oom.fuse_both _ _ _ _ _ _ q15 q6 (Int.ofNat 2000) (Int.negSucc 2019) (Int.negSucc 19) rfl
                                    have q56 := Oom.fuse_cancel _ _ _ _ _ _ q55 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q57 := Oom.fuse_left _ _ _ _ _ _ q56 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q46 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q60 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector f.n))
                                    have q61 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                    let q62 := Oom.L (2 ^ f.n)
                                    have q63 := Oom.fuse_left _ _ _ _ _ _ q61 q62 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q64 := Oom.fuse_cancel _ _ _ _ _ _ q63 q47 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q65 := Oom.fuse_both _ _ _ _ _ _ q64 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q66 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ (20 * c.dp)))
                                    have q67 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                    let q68 := Oom.V (20 * c.dp)
                                    have q69 := Oom.fuse_cancel _ _ _ _ _ _ q67 q68 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q70 := Oom.fuse_both _ _ _ _ _ _ q69 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q71 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                    have q72 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q68 (Oom.dot (Int.ofNat 20) q6 Oom.dotZ))) q71
                                    have q73 := Oom.fuse_pos _ _ _ _ _ _ q70 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q72
                                    have q74 := Oom.fuse_left _ _ _ _ _ _ q61 q68 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    let q75 := Oom.V (hi c)
                                    have q76 := Oom.fuse_cancel _ _ _ _ _ _ q74 q75 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q77 := Oom.fuse_both _ _ _ _ _ _ q76 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q78 := Oom.fuse_neg _ _ _ _ _ _ q77 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                                    have q79 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.ofNat 1) q68 Oom.dotZ)))) _ q66 q78
                                    have q80 := Oom.fuse_cancel _ _ _ _ _ _ q67 q75 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q81 := Oom.fuse_both _ _ _ _ _ _ q80 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q82 := Oom.fuse_pos _ _ _ _ _ _ q81 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q79)
                                    have q83 := Oom.fuse_left _ _ _ _ _ _ q61 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q84 := Oom.fuse_cancel _ _ _ _ _ _ q83 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q85 := Oom.fuse_both _ _ _ _ _ _ q84 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q82
                                    have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) q75 Oom.dotZ)))) _ (Oom.Laws.V_le _ _ (@Format.high c f)) q86
                                    have q88 := Oom.fuse_cancel _ _ _ _ _ _ q67 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                                    have q91 := Oom.fuse_left _ _ _ _ _ _ q61 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 q62 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                                    have q95 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q62 (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                      (2 ^ f.n))) q94
                                    have q96 := Oom.fuse_cancel _ _ _ _ _ _ q67 q62 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q95)
                                    have q99 := Oom.fuse_neg _ _ _ _ _ _ q65 rfl rfl rfl false false q98
                                    have q100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q62 Oom.dotZ)))) _ q60 q99
                                    have q101 := Oom.fuse_cancel _ _ _ _ _ _ q67 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q100)
                                    have q104 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector (lo c)))
                                    have q105 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 2019) (Int.ofNat 2020) rfl
                                    have q106 := Oom.fuse_right _ _ _ _ _ _ q105 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    let q107 := Oom.L (2 ^ lo c)
                                    have q108 := Oom.fuse_left _ _ _ _ _ _ q106 q107 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 q46 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q111 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 2020) (Int.negSucc 2019) rfl
                                    have q112 := Oom.fuse_cancel _ _ _ _ _ _ q111 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 q107 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    let q116 := Oom.V (c.dH - hi c - block c)
                                    let q117 := Oom.V (block c)
                                    let q118 := Oom.V (c.dH - hi c)
                                    have q121 := fun (q115 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q116 (Oom.dot (Int.negSucc 0) q117 (Oom.dot (Int.ofNat 1) q118 Oom.dotZ))))) (q119 : Oom.Miss false
                                      (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q116 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q116 _ _ _
                                      (@Oom.Order.step _ _ q118 q117 _ _ rfl) rfl) q115) q119
                                    have q122 := Oom.fuse_left _ _ _ _ _ _ q106 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q123 := Oom.fuse_left _ _ _ _ _ _ q122 q117 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q124 := Oom.fuse_cancel _ _ _ _ _ _ q123 q116 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q125 := Oom.fuse_both _ _ _ _ _ _ q124 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q126 := Oom.fuse_both _ _ _ _ _ _ q15 q6 (Int.ofNat 2020) (Int.negSucc 1999) (Int.ofNat 20) rfl
                                    have q127 := Oom.fuse_left _ _ _ _ _ _ q126 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                    have q128 := Oom.fuse_left _ _ _ _ _ _ q127 q118 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q117 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q131 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                                    have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 q118 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    let q136 := Oom.V c.dH
                                    have q139 := fun (q135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 (Oom.dot (Int.negSucc 0) q75 (Oom.dot (Int.ofNat 1) q136 Oom.dotZ))))) (q137 : Oom.Miss false (Oom.dot
                                      (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q118 Oom.dotZ))) => Oom.Laws.V_sub_up _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q118 _ _ _
                                      (@Oom.Order.step _ _ q136 q75 _ _ rfl) rfl) q135) q137
                                    have q140 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                                    have q141 := Oom.fuse_right _ _ _ _ _ _ q140 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    have q142 := Oom.fuse_left _ _ _ _ _ _ q141 q136 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q143 := Oom.fuse_left _ _ _ _ _ _ q142 q75 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q146 := Oom.fuse_left _ _ _ _ _ _ q131 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                    have q147 := Oom.fuse_left _ _ _ _ _ _ q146 q136 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q148 := Oom.fuse_cancel _ _ _ _ _ _ q147 q75 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q149 := Oom.fuse_both _ _ _ _ _ _ q148 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q150 := Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                                    have q151 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    let q152 := Oom.V (10 * c.dJ)
                                    have q153 := Oom.fuse_left _ _ _ _ _ _ q151 q152 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q154 := Oom.fuse_cancel _ _ _ _ _ _ q153 q136 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q155 := Oom.fuse_both _ _ _ _ _ _ q154 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q156 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q157 := Oom.fuse_cancel _ _ _ _ _ _ q156 q152 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q158 := Oom.fuse_both _ _ _ _ _ _ q157 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q159 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                    have q160 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q152 (Oom.dot (Int.ofNat 10) q8 Oom.dotZ))) q159
                                    have q161 := Oom.fuse_pos _ _ _ _ _ _ q158 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q160
                                    have q162 := Oom.fuse_neg _ _ _ _ _ _ q155 rfl rfl rfl false false q161
                                    have q163 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q136 (Oom.dot (Int.ofNat 1) q152 Oom.dotZ)))) _ q150 q162
                                    have q164 := Oom.fuse_cancel _ _ _ _ _ _ q156 q136 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q165 := Oom.fuse_both _ _ _ _ _ _ q164 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q166 := Oom.fuse_pos _ _ _ _ _ _ q165 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q163)
                                    have q169 := fun (q167 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q75 (Oom.dot (Int.negSucc 0) q68 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ (hi c) (@Eq.refl ℕ
                                      (20 * c.dp))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q68 q75 _ _ rfl) q167)
                                    have q170 := Oom.fuse_left _ _ _ _ _ _ q140 q68 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q171 := Oom.fuse_cancel _ _ _ _ _ _ q170 q75 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q172 := Oom.fuse_both _ _ _ _ _ _ q171 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q173 := Oom.fuse_cancel _ _ _ _ _ _ q131 q68 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q175 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (20 * c.dp)) _ (@Eq.refl ℕ 20)
                                    have q176 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q68 (Oom.dot (Int.negSucc 19) q6 Oom.dotZ))) q175
                                    have q177 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q176
                                    have q178 := Oom.fuse_neg _ _ _ _ _ _ q172 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q177
                                    have q179 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q169 q178)
                                    have q180 := Oom.fuse_pos _ _ _ _ _ _ q149 rfl rfl rfl true _ q166 q179
                                    have q181 := Oom.fuse_neg _ _ _ _ _ _ q145 rfl rfl rfl false false q180
                                    have q182 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10)
                                    have q183 := Oom.fuse_right _ _ _ _ _ _ q182 q6 (Int.negSucc 19) (Int.ofNat 2) rfl
                                    have q184 := Oom.fuse_right _ _ _ _ _ _ q183 q8 (Int.ofNat 10) (Int.negSucc 0) rfl
                                    have q185 := Oom.fuse_cancel _ _ _ _ _ _ q184 q118 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q186 := Oom.fuse_both _ _ _ _ _ _ q185 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q187 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999998)
                                    have q188 := Oom.fuse_both _ _ _ _ _ _ q187 q6 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q189 := Oom.fuse_cancel _ _ _ _ _ _ q188 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    let q192 := Oom.V (shield 1000000000000000000 * c.S)
                                    have q194 := fun (q191 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q192 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q192 q6 _ _ rfl) q191)
                                    have q195 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                                    have q196 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q197 := Oom.fuse_cancel _ _ _ _ _ _ q196 q192 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q198 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q199 := Oom.fuse_both _ _ _ _ _ _ q197 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q198
                                    let q201 := Oom.V (shield 1000000000000000000 * c.dS)
                                    have q203 := fun (q200 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q201 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q201 _ _ _ rfl) q200)
                                    let q205 := Oom.V (shield 1000000000000000000 * c.R)
                                    have q207 := fun (q204 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q205 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q205 _ _ _ rfl) q204)
                                    let q209 := Oom.V (shield 1000000000000000000 * c.R0)
                                    have q211 := fun (q208 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q209 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q209 _ _ _ rfl) q208)
                                    have q212 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q213 := Oom.fuse_both _ _ _ _ _ _ q212 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    let q215 := Oom.V (shield 1000000000000000000 * c.M)
                                    have q217 := fun (q214 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q215 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q215 _ _ _ rfl) q214)
                                    have q218 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q222 := fun (q220 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                                      (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q220)
                                    have q223 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                                    have q224 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q223)
                                    have q225 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q226 := Oom.fuse_both _ _ _ _ _ _ q225 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                                    have q227 := Oom.fuse_pos _ _ _ _ _ _ q226 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q224
                                    have q228 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                                    have q231 := Oom.fuse_neg _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q227
                                    have q232 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q222 q231)
                                    have q233 := Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ Oom.miss_zero q232
                                    have q234 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q235 := Oom.fuse_cancel _ _ _ _ _ _ q234 q215 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q236 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                                    have q237 := Oom.fuse_both _ _ _ _ _ _ q235 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q236
                                    have q238 := Oom.fuse_neg _ _ _ _ _ _ q237 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q233
                                    have q239 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q215 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q238
                                    have q240 := Oom.fuse_cancel _ _ _ _ _ _ q15 q215 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q241 := Oom.fuse_both _ _ _ _ _ _ q240 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q242 := Oom.fuse_pos _ _ _ _ _ _ q241 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q239)
                                    have q243 := Oom.fuse_left _ _ _ _ _ _ q5 q215 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q244 := Oom.fuse_cancel _ _ _ _ _ _ q243 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q245 := Oom.fuse_both _ _ _ _ _ _ q244 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q236
                                    have q246 := Oom.fuse_neg _ _ _ _ _ _ q245 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q242
                                    have q247 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q217 q246)
                                    have q248 := Oom.fuse_pos _ _ _ _ _ _ q213 rfl rfl rfl true _ Oom.miss_zero q247
                                    have q249 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q250 := Oom.fuse_cancel _ _ _ _ _ _ q249 q209 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q251 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                                    have q252 := Oom.fuse_both _ _ _ _ _ _ q250 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q251
                                    have q253 := Oom.fuse_neg _ _ _ _ _ _ q252 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q248
                                    have q254 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q209 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q253
                                    have q255 := Oom.fuse_cancel _ _ _ _ _ _ q15 q209 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q256 := Oom.fuse_both _ _ _ _ _ _ q255 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 0) rfl
                                    have q257 := Oom.fuse_pos _ _ _ _ _ _ q256 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q254)
                                    have q258 := Oom.fuse_left _ _ _ _ _ _ q5 q209 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q251
                                    have q261 := Oom.fuse_neg _ _ _ _ _ _ q260 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q257
                                    have q262 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q211 q261)
                                    have q263 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 0) rfl
                                    have q265 := Oom.fuse_pos _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q262
                                    have q266 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q267 := Oom.fuse_cancel _ _ _ _ _ _ q266 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q268 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q269 := Oom.fuse_both _ _ _ _ _ _ q267 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q268
                                    have q270 := Oom.fuse_neg _ _ _ _ _ _ q269 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q265
                                    have q271 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q205 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q270
                                    have q272 := Oom.fuse_cancel _ _ _ _ _ _ q15 q205 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q273 := Oom.fuse_both _ _ _ _ _ _ q272 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q274 := Oom.fuse_pos _ _ _ _ _ _ q273 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q271)
                                    have q275 := Oom.fuse_left _ _ _ _ _ _ q5 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q276 := Oom.fuse_cancel _ _ _ _ _ _ q275 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q277 := Oom.fuse_both _ _ _ _ _ _ q276 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q268
                                    have q278 := Oom.fuse_neg _ _ _ _ _ _ q277 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q274
                                    have q279 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q207 q278)
                                    have q280 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q279
                                    have q283 := Oom.fuse_left _ _ _ _ _ _ q195 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q284 := Oom.fuse_cancel _ _ _ _ _ _ q283 q201 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q285 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q286 := Oom.fuse_both _ _ _ _ _ _ q284 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q285
                                    have q287 := Oom.fuse_neg _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q282
                                    have q288 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q201 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q287
                                    have q289 := Oom.fuse_cancel _ _ _ _ _ _ q15 q201 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q290 := Oom.fuse_both _ _ _ _ _ _ q289 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q291 := Oom.fuse_pos _ _ _ _ _ _ q290 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q288)
                                    have q292 := Oom.fuse_left _ _ _ _ _ _ q5 q201 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q293 := Oom.fuse_cancel _ _ _ _ _ _ q292 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q294 := Oom.fuse_both _ _ _ _ _ _ q293 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q285
                                    have q295 := Oom.fuse_neg _ _ _ _ _ _ q294 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q291
                                    have q296 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q203 q295)
                                    have q297 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q298 := Oom.fuse_both _ _ _ _ _ _ q297 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q299 := Oom.fuse_pos _ _ _ _ _ _ q298 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q296
                                    have q300 := Oom.fuse_neg _ _ _ _ _ _ q199 rfl rfl rfl false false q299
                                    have q301 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q192 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q300
                                    have q302 := Oom.fuse_cancel _ _ _ _ _ _ q15 q192 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q303 := Oom.fuse_both _ _ _ _ _ _ q302 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                      (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                                    have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q301)
                                    have q305 := Oom.fuse_left _ _ _ _ _ _ q5 q192 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q198
                                    have q308 := Oom.fuse_neg _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q304
                                    have q309 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q194 q308)
                                    have q310 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q311 := Oom.fuse_cancel _ _ _ _ _ _ q310 q6 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q312 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                    have q313 := Oom.fuse_both _ _ _ _ _ _ q311 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q312
                                    have q314 := Oom.fuse_pos _ _ _ _ _ _ q313 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q309
                                    let q316 := Oom.V (shield 1000000000000000000 * c.dp)
                                    have q318 := fun (q315 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 0) q316 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                                      (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q316 q8 _ _ rfl) q315)
                                    have q319 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                                    have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q316 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q321 := Oom.fuse_cancel _ _ _ _ _ _ q320 q8 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q323 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                                    have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 q316 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q326 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q316 (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                                      (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                                    have q327 := Oom.fuse_pos _ _ _ _ _ _ q325 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q326
                                    have q328 := Oom.fuse_neg _ _ _ _ _ _ q322 rfl rfl rfl false false q327
                                    have q329 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q318 q328)
                                    have q330 := Oom.fuse_pos _ _ _ _ _ _ q190 rfl rfl rfl true _ q314 q329
                                    have q331 := Oom.fuse_neg _ _ _ _ _ _ q186 rfl rfl rfl false false q330
                                    have q332 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q139 q181 q331)
                                    have q333 := Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl true _ Oom.miss_zero q332
                                    let q335 := Oom.V (shield 2000 * c.dp)
                                    have q336 := Oom.eq_le _ (block c) (@Eq.refl ℕ (shield 2000 * c.dp))
                                    have q338 := fun (q334 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q117 (Oom.dot (Int.negSucc 0) q335 Oom.dotZ)))) => Oom.Laws.V_le _ _ q336 (@Oom.Order.restore _ _ _ _
                                      (@Oom.Order.step _ _ q335 q117 _ _ rfl) q334)
                                    have q339 := Oom.fuse_cancel _ _ _ _ _ _ q35 q335 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q340 := Oom.fuse_both _ _ _ _ _ _ q339 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q341 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (shield 2000 * c.dp)) _ (shield_eq 2000)
                                    have q342 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q335 (Oom.dot (Int.negSucc 1999) q6 Oom.dotZ))) q341
                                    have q343 := Oom.fuse_pos _ _ _ _ _ _ q340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q342
                                    have q344 := Oom.fuse_left _ _ _ _ _ _ q39 q335 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q345 := Oom.fuse_cancel _ _ _ _ _ _ q344 q117 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q346 := Oom.fuse_both _ _ _ _ _ _ q345 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q347 := Oom.fuse_neg _ _ _ _ _ _ q346 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q343
                                    have q348 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q338 q347)
                                    have q349 := Oom.fuse_pos _ _ _ _ _ _ q130 rfl rfl rfl true _ q333 q348
                                    have q350 := Oom.fuse_neg _ _ _ _ _ _ q125 rfl rfl rfl false false q349
                                    have q351 := Oom.fuse_right _ _ _ _ _ _ q182 q6 (Int.negSucc 2019) (Int.ofNat 202) rfl
                                    have q352 := Oom.fuse_right _ _ _ _ _ _ q351 q8 (Int.ofNat 10) (Int.negSucc 0) rfl
                                    have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q116 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q355 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 999999999999999798)
                                    have q356 := Oom.fuse_both _ _ _ _ _ _ q355 q6 (Int.ofNat 202) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                                    have q357 := Oom.fuse_cancel _ _ _ _ _ _ q356 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q358 := Oom.fuse_both _ _ _ _ _ _ q357 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q359 := Oom.fuse_pos _ _ _ _ _ _ q358 rfl rfl rfl true _ q314 q329
                                    have q360 := Oom.fuse_neg _ _ _ _ _ _ q354 rfl rfl rfl false false q359
                                    have q361 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q121 q350 q360)
                                    have q362 := Oom.fuse_cancel _ _ _ _ _ _ q112 q116 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q364 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q361
                                    have q365 := Oom.fuse_left _ _ _ _ _ _ q106 q116 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 (Oom.V (lo c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q368 := Oom.fuse_neg _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q364
                                    have q369 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (lo c)) (Oom.dot (Int.ofNat 1) q116 Oom.dotZ)))) _ (@Oom.Laws.V_le _ _
                                      (@Oom.eq_le _ _ rfl)) q368
                                    have q370 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q371 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q372 := Oom.fuse_pos _ _ _ _ _ _ q371 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q369)
                                    have q373 := Oom.fuse_left _ _ _ _ _ _ q106 (Oom.V (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q107 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q376 := Oom.fuse_neg _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q372
                                    have q377 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q107 (Oom.dot (Int.ofNat 1) (Oom.V (lo c)) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                                      (2 ^ lo c))) q376
                                    have q378 := Oom.fuse_pos _ _ _ _ _ _ q114 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q377)
                                    have q379 := Oom.fuse_neg _ _ _ _ _ _ q110 rfl rfl rfl false false q378
                                    have q380 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q46 (Oom.dot (Int.ofNat 1) q107 Oom.dotZ)))) _ q104 q379
                                    have q381 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ q103 (Oom.FM.Forward.toHolds _ _ q380)
                                    have q382 := Oom.fuse_neg _ _ _ _ _ _ q54 rfl rfl rfl false false q381
                                    have q383 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10) (Int.ofNat 1)
                                    have q384 := Oom.fuse_both _ _ _ _ _ _ q383 q6 (Int.ofNat 2000) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999997999) rfl
                                    have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q8 (Int.negSucc 9) (Int.ofNat 1) rfl
                                    have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q387 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998000)
                                      (Int.ofNat 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q388 := Oom.fuse_cancel _ _ _ _ _ _ q387 q6 (Int.negSucc 9999999999999997999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q389 := @Eq.refl ℤ (Int.negSucc 9999999999999998000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q390 := Oom.fuse_both _ _ _ _ _ _ q388 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q389
                                    have q391 := Oom.fuse_pos _ _ _ _ _ _ q390 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q309
                                    have q392 := Oom.fuse_pos _ _ _ _ _ _ q386 rfl rfl rfl true _ q391 q329
                                    have q393 := Oom.fuse_cancel _ _ _ _ _ _ q40 q41 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q394 := Oom.fuse_both _ _ _ _ _ _ q393 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q395 := Oom.fuse_neg _ _ _ _ _ _ q394 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
                                    have q396 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q50 q382 q395)
                                    have q397 := Oom.fuse_cancel _ _ _ _ _ _ q36 q41 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q398 := Oom.fuse_both _ _ _ _ _ _ q397 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q399 := Oom.fuse_pos _ _ _ _ _ _ q398 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q396
                                    have q400 := Oom.fuse_neg _ _ _ _ _ _ q44 rfl rfl rfl false false q399
                                    have q401 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q22 (Oom.dot (Int.ofNat 1) q41 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                                      (@Nat.card_prod _ _))) q400
                                    have q402 := Oom.fuse_pos _ _ _ _ _ _ q38 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q401)
                                    have q404 := fun (q403 : Vec f.n × Vec (lo c)) => Nat.le_refl (probe c)
                                    have q405 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 256) (Int.negSucc 255) rfl
                                    let q406 := Oom.L (probe c)
                                    have q407 := Oom.fuse_left _ _ _ _ _ _ q405 q406 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q408 := Oom.fuse_cancel _ _ _ _ _ _ q407 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q409 := Oom.fuse_both _ _ _ _ _ _ q408 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q410 := Oom.eq_le (probe c) _ (@Eq.refl ℕ (c.p ^ shield 256))
                                    have q411 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ shield 256)) _ (shield_eq 256) (@Eq.refl Bool true)
                                    have q412 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 256)
                                    have q413 := Oom.fuse_right _ _ _ _ _ _ q412 q6 (Int.ofNat 256) (Int.negSucc 0) rfl
                                    let q414 := Oom.L c.p
                                    have q415 := Oom.fuse_left _ _ _ _ _ _ q413 q414 (Int.ofNat 256) (Int.ofNat 1) rfl
                                    let q416 := Oom.L (c.p ^ shield 256)
                                    have q417 := Oom.fuse_cancel _ _ _ _ _ _ q415 q416 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q419 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                                    have q420 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    let q421 := Oom.L (2 ^ c.dp)
                                    have q422 := Oom.fuse_left _ _ _ _ _ _ q420 q421 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q414 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q425 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q426 := Oom.fuse_cancel _ _ _ _ _ _ q425 q421 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q427 := Oom.fuse_both _ _ _ _ _ _ q426 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q428 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q421 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                    have q429 := Oom.fuse_pos _ _ _ _ _ _ q427 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q428
                                    have q430 := Oom.fuse_neg _ _ _ _ _ _ q424 rfl rfl rfl false false q429
                                    have q431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q414 (Oom.dot (Int.ofNat 1) q421 Oom.dotZ)))) _ q419 q430
                                    have q432 := Oom.fuse_cancel _ _ _ _ _ _ q425 q414 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q433 := Oom.fuse_both _ _ _ _ _ _ q432 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q434 := Oom.fuse_pos _ _ _ _ _ _ q433 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q431)
                                    have q435 := Oom.fuse_neg _ _ _ _ _ _ q418 rfl rfl rfl false false q434
                                    have q436 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 256) (Int.ofNat 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q437 := Oom.fuse_cancel _ _ _ _ _ _ q436 q6 (Int.negSucc 255) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q438 := @Eq.refl ℤ (Int.negSucc 256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q439 := Oom.fuse_both _ _ _ _ _ _ q437 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q438
                                    have q440 := Oom.fuse_pos _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q309
                                    have q441 := Oom.fuse_cancel _ _ _ _ _ _ q405 q416 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                    have q443 := Oom.fuse_neg _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q440
                                    have q444 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q416 (Oom.dot (Int.ofNat 256) q414 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                                      (Oom.dot (Int.negSucc 0) q416 Oom.dotZ))) _ q411 q435 q443
                                    have q445 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.negSucc 255) (Int.ofNat 256) rfl
                                    have q446 := Oom.fuse_cancel _ _ _ _ _ _ q445 q416 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q447 := Oom.fuse_both _ _ _ _ _ _ q446 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q448 := Oom.fuse_pos _ _ _ _ _ _ q447 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q444)
                                    have q449 := Oom.fuse_left _ _ _ _ _ _ q405 q416 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q450 := Oom.fuse_cancel _ _ _ _ _ _ q449 q406 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q451 := Oom.fuse_both _ _ _ _ _ _ q450 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q452 := Oom.fuse_neg _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q448
                                    have q453 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q406 (Oom.dot (Int.ofNat 1) q416 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q410) q452
                                    have q454 := Oom.fuse_cancel _ _ _ _ _ _ q445 q406 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q453)
                                    have q457 := Oom.fuse_neg _ _ _ _ _ _ q409 rfl rfl rfl false false q456
                                    have q458 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q21 (Oom.dot (Int.ofNat 1) q406 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q404)) q457
                                    have q459 := Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ q402 (Oom.FM.Forward.toHolds _ _ q458)
                                    have q460 := Oom.fuse_neg _ _ _ _ _ _ q29 rfl rfl rfl false false q459
                                    have q461 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999998256)
                                      (Int.ofNat 9999999999999998256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q462 := Oom.fuse_cancel _ _ _ _ _ _ q461 q6 (Int.negSucc 9999999999999998255) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q463 := @Eq.refl ℤ (Int.negSucc 9999999999999998256000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q464 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q463
                                    have q465 := Oom.fuse_pos _ _ _ _ _ _ q464 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q309
                                    have q466 := Oom.fuse_both _ _ _ _ _ _ q383 q6 (Int.ofNat 1744) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999998255) rfl
                                    have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q8 (Int.negSucc 9) (Int.ofNat 1) rfl
                                    have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q469 := Oom.fuse_pos _ _ _ _ _ _ q468 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q465 q329
                                    have q470 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q471 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q472 := Oom.fuse_neg _ _ _ _ _ _ q471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q469
                                    have q473 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q25 q460 q472)
                                    have q474 := Oom.fuse_pos _ _ _ _ _ _ q19 rfl rfl rfl true _ Oom.miss_zero q473
                                    have q475 := Oom.fuse_neg _ _ _ _ _ _ q14 rfl rfl rfl false false q474
                                    have q476 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1724)
                                    have q477 := Oom.fuse_both _ _ _ _ _ _ q476 q6 (Int.negSucc 1743) (Int.ofNat 20) (Int.negSucc 0) rfl
                                    have q478 := Oom.fuse_cancel _ _ _ _ _ _ q477 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    have q479 := Oom.fuse_cancel _ _ _ _ _ _ q478 q12 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    let q482 := Oom.L q3
                                    have q485 := Oom.fuse_right _ _ _ _ _ _ q61 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q486 := Oom.fuse_left _ _ _ _ _ _ q485 q482 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q487 := Oom.fuse_cancel _ _ _ _ _ _ q486 q12 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q488 := Oom.fuse_both _ _ _ _ _ _ q487 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    let q490 := Oom.L c.q
                                    let q491 := Oom.L q2
                                    let q492 := Oom.dot (Int.negSucc 0) q491 Oom.dotZ
                                    have q496 := fun (q489 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q482 (Oom.dot (Int.negSucc 0) q490 q492)))) (q493 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q492))
                                      (q494 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q490 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q482 _ _ _
                                      (@Oom.Order.step _ _ q491 q490 _ q492 rfl) rfl) q489) q493 q494
                                    have q497 := Oom.fuse_left _ _ _ _ _ _ q485 q491 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q498 := Oom.fuse_left _ _ _ _ _ _ q497 q490 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q499 := Oom.fuse_cancel _ _ _ _ _ _ q498 q482 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q500 := Oom.fuse_both _ _ _ _ _ _ q499 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q501 := Oom.fuse_cancel _ _ _ _ _ _ q67 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    have q502 := Oom.fuse_left _ _ _ _ _ _ q501 q491 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q503 := Oom.fuse_cancel _ _ _ _ _ _ q502 q490 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q504 := Oom.fuse_both _ _ _ _ _ _ q503 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q505 := And.left (Oom.Laws.L_add_lo _ _ _ (@Eq.refl ℕ q2))
                                    have q506 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q507 := Oom.fuse_cancel _ _ _ _ _ _ q506 q491 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q508 := Oom.fuse_both _ _ _ _ _ _ q507 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q509 := Oom.fuse_cancel _ _ _ _ _ _ q15 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q511 := Oom.fuse_pos _ _ _ _ _ _ q510 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
                                    have q512 := Oom.fuse_neg _ _ _ _ _ _ q508 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q511
                                    have q513 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q491 (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) _ q505 q512
                                    have q514 := Oom.fuse_cancel _ _ _ _ _ _ q15 q491 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q515 := Oom.fuse_both _ _ _ _ _ _ q514 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q516 := Oom.fuse_pos _ _ _ _ _ _ q515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q513)
                                    let q518 := Oom.L (c.H / c.p ^ 20)
                                    have q520 := fun (q517 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q490 (Oom.dot (Int.negSucc 0) q518 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                      (Scale.q_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q518 q490 _ _ rfl) q517)
                                    have q521 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                                    have q522 := Oom.binary_eq _ _ (Scale.H_eq c) (Binary.pow c.dH q521)
                                    have q523 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q521)
                                    have q524 := Oom.Laws.L_div_exact _ _ _ rfl q522 (Binary.pow 20 q523)
                                    let q525 := Oom.L (c.p ^ 20)
                                    have q526 := Oom.fuse_left _ _ _ _ _ _ q61 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q527 := Oom.fuse_right _ _ _ _ _ _ q526 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q528 := Oom.fuse_left _ _ _ _ _ _ q527 (Oom.L c.H) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q529 := Oom.fuse_cancel _ _ _ _ _ _ q528 q518 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q531 := Oom.fuse_left _ _ _ _ _ _ q15 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
                                    have q532 := Oom.fuse_left _ _ _ _ _ _ q531 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    have q534 := Oom.fuse_cancel _ _ _ _ _ _ q533 (Oom.L c.H) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q535 := Oom.fuse_both _ _ _ _ _ _ q534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q536 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                    have q537 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 20)
                                    have q538 := Oom.fuse_right _ _ _ _ _ _ q537 q6 (Int.ofNat 20) (Int.negSucc 0) rfl
                                    have q539 := Oom.fuse_left _ _ _ _ _ _ q538 q414 (Int.ofNat 20) (Int.ofNat 1) rfl
                                    have q540 := Oom.fuse_cancel _ _ _ _ _ _ q539 q525 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q541 := Oom.fuse_both _ _ _ _ _ _ q540 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q542 := Oom.fuse_neg _ _ _ _ _ _ q541 rfl rfl rfl false false q434
                                    have q543 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 20) (Int.ofNat 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q544 := Oom.fuse_cancel _ _ _ _ _ _ q543 q6 (Int.negSucc 19) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q545 := @Eq.refl ℤ (Int.negSucc 20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q546 := Oom.fuse_both _ _ _ _ _ _ q544 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q545
                                    have q547 := Oom.fuse_pos _ _ _ _ _ _ q546 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q309
                                    have q548 := Oom.fuse_cancel _ _ _ _ _ _ q61 q525 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                    have q550 := Oom.fuse_neg _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q547
                                    let q551 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 Oom.dotZ)
                                    have q552 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q525 (Oom.dot (Int.ofNat 20) q414 Oom.dotZ)))) (Oom.Miss false q551) _ q536 q542 q550
                                    have q553 := Oom.fuse_cancel _ _ _ _ _ _ q67 q525 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q554 := Oom.fuse_both _ _ _ _ _ _ q553 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q555 := Oom.fuse_pos _ _ _ _ _ _ q554 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q552)
                                    let q557 := Oom.L (2 ^ c.dH)
                                    have q559 := fun (q556 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.H) (Oom.dot (Int.negSucc 0) q557 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                      (Scale.H_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q557 _ _ _ rfl) q556)
                                    have q560 := Oom.fuse_right _ _ _ _ _ _ q5 q8 (Int.negSucc 9) (Int.ofNat 10) rfl
                                    have q561 := Oom.fuse_left _ _ _ _ _ _ q560 q557 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 (Oom.L c.H) (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q566 := fun (q564 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q136 (Oom.dot (Int.negSucc 0) q152 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                      (Scale.dH_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q152 q136 _ _ rfl) q564)
                                    have q567 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 10) (Int.negSucc 9) rfl
                                    have q568 := Oom.fuse_cancel _ _ _ _ _ _ q567 q152 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q569 := Oom.fuse_both _ _ _ _ _ _ q568 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q570 := Oom.Laws.V_mul_l_lo _ _ _ (@Eq.refl ℕ (10 * c.dJ)) _ (@Eq.refl ℕ 10)
                                    have q571 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q152 (Oom.dot (Int.negSucc 9) q8 Oom.dotZ))) q570
                                    have q572 := Oom.fuse_pos _ _ _ _ _ _ q569 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q571
                                    have q573 := Oom.fuse_left _ _ _ _ _ _ q560 q152 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q136 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q576 := Oom.fuse_neg _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q572
                                    have q577 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q566 q576)
                                    have q578 := Oom.fuse_cancel _ _ _ _ _ _ q567 q136 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q580 := Oom.fuse_pos _ _ _ _ _ _ q579 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q577
                                    have q581 := Oom.fuse_left _ _ _ _ _ _ q560 q136 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q557 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q584 := Oom.fuse_neg _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q580
                                    have q585 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q557 (Oom.dot (Int.negSucc 0) q136 Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ
                                      (2 ^ c.dH))) q584
                                    have q586 := Oom.fuse_cancel _ _ _ _ _ _ q567 q557 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q585)
                                    have q589 := Oom.fuse_neg _ _ _ _ _ _ q563 rfl rfl rfl false false q588
                                    have q590 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q559 q589)
                                    have q591 := Oom.fuse_pos _ _ _ _ _ _ q535 rfl rfl rfl true _ q555 q590
                                    have q592 := Oom.fuse_neg _ _ _ _ _ _ q530 rfl rfl rfl false false q591
                                    have q593 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ 20)) _ (@Eq.refl ℕ 20) (@Eq.refl Bool true)
                                    have q594 := Oom.fuse_right _ _ _ _ _ _ q537 q6 (Int.negSucc 19) (Int.ofNat 1) rfl
                                    have q595 := Oom.fuse_left _ _ _ _ _ _ q594 q414 (Int.negSucc 19) (Int.negSucc 0) rfl
                                    have q596 := Oom.fuse_cancel _ _ _ _ _ _ q595 q525 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q597 := Oom.fuse_both _ _ _ _ _ _ q596 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q600 := fun (q598 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q414 (Oom.dot (Int.negSucc 0) q421 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                                      (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q421 q414 _ _ rfl) q598)
                                    have q601 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q421 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q414 (Int.ofNat 1) (Int.ofNat 1) rfl
                                    have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q605 := Oom.fuse_cancel _ _ _ _ _ _ q15 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                                    have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q421 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q608 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q421 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                                    have q609 := Oom.fuse_pos _ _ _ _ _ _ q607 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q608
                                    have q610 := Oom.fuse_neg _ _ _ _ _ _ q604 rfl rfl rfl false false q609
                                    have q611 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q600 q610)
                                    have q612 := Oom.fuse_cancel _ _ _ _ _ _ q605 q414 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                                    have q614 := Oom.fuse_pos _ _ _ _ _ _ q613 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q611
                                    have q615 := Oom.fuse_neg _ _ _ _ _ _ q597 rfl rfl rfl false false q614
                                    have q616 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q525 (Oom.dot (Int.negSucc 19) q414 Oom.dotZ)))) _ q593 q615
                                    have q617 := Oom.fuse_right _ _ _ _ _ _ q15 q6 (Int.negSucc 19) (Int.negSucc 19) rfl
                                    have q618 := Oom.fuse_cancel _ _ _ _ _ _ q617 q525 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q619 := Oom.fuse_both _ _ _ _ _ _ q618 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                    have q620 := Oom.fuse_pos _ _ _ _ _ _ q546 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q309
                                    have q621 := Oom.fuse_pos _ _ _ _ _ _ q619 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q620 (Oom.FM.Forward.toHolds _ _ q616)
                                    let q622 := Oom.dot (Int.negSucc 9) q8 (Oom.dot (Int.ofNat 20) q6 Oom.dotZ)
                                    have q623 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q518 q622))) _ q621
                                    have q624 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q518 (Oom.dot (Int.negSucc 0) (Oom.L c.H) (Oom.dot (Int.ofNat 1) q525 Oom.dotZ)))))
                                      (Oom.Miss false q551) _ q524 q592 q623
                                    have q625 := Oom.fuse_cancel _ _ _ _ _ _ q501 q518 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q627 := Oom.fuse_pos _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q624)
                                    have q628 := Oom.fuse_left _ _ _ _ _ _ q485 q518 (Int.negSucc 0) (Int.negSucc 0) rfl
                                    have q629 := Oom.fuse_cancel _ _ _ _ _ _ q628 q490 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q630 := Oom.fuse_both _ _ _ _ _ _ q629 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q631 := Oom.fuse_neg _ _ _ _ _ _ q630 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q627
                                    have q632 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q520 q631)
                                    have q633 := Oom.fuse_pos _ _ _ _ _ _ q504 rfl rfl rfl true _ q516 q632
                                    have q634 := Oom.fuse_neg _ _ _ _ _ _ q500 rfl rfl rfl false false q633
                                    have q635 := Oom.fuse_right _ _ _ _ _ _ q15 q6 (Int.ofNat 20) (Int.ofNat 20) rfl
                                    have q636 := Oom.fuse_right _ _ _ _ _ _ q635 q8 (Int.negSucc 9) (Int.negSucc 9) rfl
                                    have q637 := Oom.fuse_cancel _ _ _ _ _ _ q636 q490 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q638 := Oom.fuse_both _ _ _ _ _ _ q637 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                                    have q639 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 9999999999999999980)
                                      (Int.ofNat 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                                    have q640 := Oom.fuse_cancel _ _ _ _ _ _ q639 q6 (Int.negSucc 9999999999999999979) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q641 := @Eq.refl ℤ (Int.negSucc 9999999999999999980000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                                    have q642 := Oom.fuse_both _ _ _ _ _ _ q640 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                                      (Int.negSucc 0) q641
                                    have q643 := Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q309
                                    have q644 := Oom.fuse_both _ _ _ _ _ _ q383 q6 (Int.ofNat 20) (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999979) rfl
                                    have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 q8 (Int.negSucc 9) (Int.ofNat 1) rfl
                                    have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                                    have q647 := Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q643 q329
                                    have q648 := Oom.fuse_pos _ _ _ _ _ _ q638 rfl rfl rfl false _ q647 q632
                                    let q649 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q482 q622)
                                    have q650 := Oom.FM.Forward.constImp (Oom.Miss false q649) _ q648
                                    have q651 := Oom.FM.Forward.lift3 _ _ _ _ q496 q634 (@Oom.FM.Forward.constImp _ _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ q492 _ _ q514 _ _ _ _ (@Eq.refl ℤ (Int.negSucc 0))) (@Eq.refl Bool true)
                                      (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg false (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q513))) q650
                                    have q652 := Oom.fuse_cancel _ _ _ _ _ _ q501 q482 (Int.negSucc 0) (Int.ofNat 1) rfl
                                    have q653 := Oom.fuse_both _ _ _ _ _ _ q652 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                                    have q654 := Oom.fuse_pos _ _ _ _ _ _ q653 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q651)
                                    have q655 := Oom.fuse_neg _ _ _ _ _ _ q488 rfl rfl rfl true true q654
                                    have q659 := fun (q1 : Nat.lt q3 (∑ x : Vec f.n × Vec (lo c), probe c)) => have q484 := (fun (q481 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q12 (Oom.dot
                                      (Int.negSucc 0) q482 Oom.dotZ)))) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q482 q12 _ _ rfl) q481) :); have q656 := (Oom.FM.Forward.toHolds _ _
                                      (Oom.FM.Forward.lift1 _ _ q484 q655) :); have q657 := (Oom.fuse_pos _ _ _ _ _ _ q480 rfl rfl rfl false _ q314 q656 :);
                                      (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q12 (Oom.dot (Int.ofNat 1) q10 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.sum_bound _ _ _)) q475 q657 :)
                                    exact Nat.le_of_not_gt q659)) le_rfl) (by
    rw [sum_comm, sum_mul]
    exact sum_le_sum fun _ _ => x.per_side _ _ _ see _ _)

omit see

/-- Gate factor on cable data. -/
def factor (b) (z : f.Pos) :=
  (x.row.gate z).sign (x.front.1.lines.ext (air ext) z) (x.row.graph.feed b z)

lemma cast (i : ℤ) (h : |i| ≤ 1) : (SignType.sign i : ℚ) = (i : ℚ) := by
  rw [abs_le] at h
  rcases (show i = -1 ∨ i = 0 ∨ i = 1 by omega) with rfl | rfl | rfl <;> norm_num

include see in
lemma sign (d : c.Dictionary)
    (works : (w).Computes k (d (w).ports.size (key w))) :
    ((k.job key x.front v).eval d ext u : ℚ) =
      ∏ i, (x.factor ext (x.payload.get u).val (v, i) : ℚ) := by
  change ((d (w).ports.size (key w)).eval ((w).ports.size.val + 1) y : ℚ) = _
  rw [works y (x.lap _ _ _ see _) (x.total_time _ _ _ see _), cast_sign_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [Panel.sign, x.gate _ _ _ see, x.letter, x.feed _ _ _ see]
  exact cast _ (x.ok.1.small _ _ _)

/-- Product on cable assignment. -/
def product (b : ↥(x.row.input)) := ∏ z, (x.factor ext b.val z : ℚ)

lemma value : k.stage.value x.front x.files ext =
    2 ^ x.front.1.exponent.val * ∑ b, x.product ext b := by
  change _ * ((x.row.eval _) : ℚ) = _
  rw [Row.eval, ← sum_attach, attach_eq_univ, Int.cast_sum]
  simp only [Int.cast_prod]; rfl

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index.Point

namespace OAI.NumberTheory.HeckeWeil.Flats.Press.Index

open scoped Circuit

variable {c : Scale} {f : Format c} (k : Index f)

/-- Dictionary obligation for evaluation jobs. -/
def Works (key : Panel f → c.TaskKey) (d : c.Dictionary) : Prop :=
  ∀ w i, Panel.Computes w k (d i (key w))

set_option maxHeartbeats 4000000 in
lemma reserve {n} (no : n < c.p) :
    ∃ key, Reserved n (n + 1) (k.Works key) :=
  dedicate (fun w => Panel.Computes w k) (fun w => w.computes k)
    (short_of_width _ _ (by (set_option backward.isDefEq.respectTransparency false in
                             let q2 := width (Panel f)
                             have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                             let q4 := Oom.V c.dS
                             have q5 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 2) (Int.negSucc 1) rfl
                             let q6 := Oom.V c.dp
                             have q7 := Oom.fuse_right _ _ _ _ _ _ q5 q6 (Int.ofNat 21) (Int.negSucc 20) rfl
                             let q8 := Oom.L (width ((f.D.ty × Bool → Vec f.n × Vec (lo c)) × (Vec f.n × f.J.ty → Option (Vec (lo c))) × (f.D.ty × Bool → Fin (limit c))))
                             have q9 := Oom.fuse_left _ _ _ _ _ _ q7 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q10 := Oom.L q2
                             have q11 := Oom.fuse_cancel _ _ _ _ _ _ q9 q10 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q12 := Oom.fuse_both _ _ _ _ _ _ q11 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) rfl
                             have q13 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                             have q14 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 1) (Int.ofNat 2) rfl
                             have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 20) (Int.ofNat 21) rfl
                             have q16 := Oom.fuse_cancel _ _ _ _ _ _ q15 q8 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q17 := Oom.fuse_both _ _ _ _ _ _ q16 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) rfl
                             have q18 := @Finite.instProd _ _ (@Finite.of_fintype f.D.ty f.D.fin) Bool.instFinite
                             have q21 := fun (q20 : Fin f.n) => Circuit.instFinitePinZModOfNatNat
                             have q22 := @instFinitePinForall _ _ _ (@Finite.of_fintype (Fin f.n) (Fin.fintype f.n)) q21
                             have q23 := @Finite.of_fintype (Fin (lo c)) (Fin.fintype (lo c))
                             have q25 := fun (q24 : Fin (lo c)) => Circuit.instFinitePinZModOfNatNat
                             have q26 := @instFinitePinProd _ _ _ _ q22 (@instFinitePinForall _ _ _ q23 q25)
                             have q27 := @instFinitePinForall _ _ _ q18 (fun (q19 : f.D.ty × Bool) => q26)
                             have q29 := @Nat.instNeZeroSucc 1
                             have q30 := fun (q28 : Fin f.n) => @Finite.of_fintype (ZMod 2) (ZMod.fintype 2)
                             have q31 := @Pi.finite _ _ (@Finite.of_fintype (Fin f.n) (Fin.fintype f.n)) q30
                             have q32 := @Finite.instProd _ _ q31 (@Finite.of_fintype f.J.ty f.J.fin)
                             have q34 := @instFinitePinOption _ _ (@instFinitePinForall _ _ _ q23 q25)
                             have q35 := @instFinitePinForall _ _ _ q32 (fun (q33 : Vec f.n × f.J.ty) => q34)
                             have q37 := fun (q36 : f.D.ty × Bool) => @instFinitePinFin (limit c)
                             have q38 := @instFinitePinProd _ _ _ _ q35 (@instFinitePinForall _ _ _ q18 q37)
                             have q39 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_prod _ _ _ _ q27 q38))
                             let q40 := width (f.D.ty × Bool → Vec f.n × Vec (lo c))
                             let q41 := width ((Vec f.n × f.J.ty → Option (Vec (lo c))) × (f.D.ty × Bool → Fin (limit c)))
                             let q42 := q40 + q41
                             have q43 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q42))
                             have q44 := Oom.fuse_left _ _ _ _ _ _ q14 q6 (Int.negSucc 20) (Int.negSucc 20) rfl
                             let q45 := Oom.L c.M
                             have q46 := Oom.fuse_right _ _ _ _ _ _ q44 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q47 := Oom.L q40
                             have q48 := Oom.fuse_cancel _ _ _ _ _ _ q46 q47 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q50 := Oom.V c.M
                             have q51 := Oom.fuse_right _ _ _ _ _ _ q13 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q52 := Oom.fuse_left _ _ _ _ _ _ q51 q6 (Int.negSucc 20) (Int.negSucc 20) rfl
                             have q53 := Oom.fuse_cancel _ _ _ _ _ _ q52 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q54 := Oom.fuse_both _ _ _ _ _ _ q53 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 1)
                             have q56 := Oom.fuse_left _ _ _ _ _ _ q55 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q57 := Oom.fuse_right _ _ _ _ _ _ q56 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20999999999999999999999999999999999999) rfl
                             have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q6 (Int.negSucc 20) (Int.ofNat 1) rfl
                             have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q60 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000) (Int.ofNat 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                             have q61 := @Eq.refl ℤ (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998)
                             have q62 := Oom.fuse_both _ _ _ _ _ _ q60 q50 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q61
                             have q63 := Oom.fuse_cancel _ _ _ _ _ _ q62 q4 (Int.negSucc 20999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q64 := Oom.fuse_both _ _ _ _ _ _ q63 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q65 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                             have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q67 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                             have q70 := fun (q68 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q50 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q50 _ _ rfl) q68)
                             have q71 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                             have q72 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q71)
                             have q73 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q74 := Oom.fuse_both _ _ _ _ _ _ q73 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                             have q75 := Oom.fuse_pos _ _ _ _ _ _ q74 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q72
                             have q76 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q77 := Oom.fuse_cancel _ _ _ _ _ _ q76 q50 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q78 := Oom.fuse_both _ _ _ _ _ _ q77 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                             have q79 := Oom.fuse_neg _ _ _ _ _ _ q78 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q75
                             have q80 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q70 q79)
                             have q81 := Oom.fuse_pos _ _ _ _ _ _ q67 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             let q83 := Oom.V (shield 1000000000000000000 * c.R)
                             have q85 := fun (q82 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q4 (Oom.dot (Int.negSucc 0) q83 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q83 q4 _ _ rfl) q82)
                             have q86 := Oom.fuse_right _ _ _ _ _ _ q3 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                             have q87 := Oom.fuse_left _ _ _ _ _ _ q86 q83 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q88 := Oom.fuse_cancel _ _ _ _ _ _ q87 q4 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q90 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                             have q91 := Oom.fuse_right _ _ _ _ _ _ q90 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                             have q92 := Oom.fuse_left _ _ _ _ _ _ q91 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                             have q93 := Oom.fuse_cancel _ _ _ _ _ _ q92 q83 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q94 := Oom.fuse_both _ _ _ _ _ _ q93 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q96 := Oom.V (shield 1000000000000000000 * c.R0)
                             have q98 := fun (q95 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q96 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q96 _ _ _ rfl) q95)
                             have q99 := Oom.fuse_right _ _ _ _ _ _ q3 q50 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                             have q100 := Oom.fuse_left _ _ _ _ _ _ q99 q96 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q101 := Oom.fuse_cancel _ _ _ _ _ _ q100 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q103 := Oom.fuse_right _ _ _ _ _ _ q90 q50 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q104 := Oom.fuse_left _ _ _ _ _ _ q103 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                             have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q96 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q108 := Oom.V (shield 1000000000000000000 * c.M)
                             have q110 := fun (q107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q108 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q108 _ _ _ rfl) q107)
                             have q111 := Oom.fuse_right _ _ _ _ _ _ q3 q50 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q112 := Oom.fuse_left _ _ _ _ _ _ q111 q108 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q113 := Oom.fuse_cancel _ _ _ _ _ _ q112 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q114 := Oom.fuse_both _ _ _ _ _ _ q113 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q115 := Oom.fuse_cancel _ _ _ _ _ _ q13 q50 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 q108 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q118 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q108 (Oom.dot (Int.negSucc 999999999999999999) q50 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                               (shield_eq 1000000000000000000))
                             have q119 := Oom.fuse_pos _ _ _ _ _ _ q117 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q118
                             have q120 := Oom.fuse_neg _ _ _ _ _ _ q114 rfl rfl rfl false false q119
                             have q121 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q110 q120)
                             have q122 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q124 := Oom.fuse_pos _ _ _ _ _ _ q123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q121
                             have q125 := Oom.fuse_neg _ _ _ _ _ _ q106 rfl rfl rfl false false q124
                             have q126 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q96 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q125
                             have q127 := Oom.fuse_cancel _ _ _ _ _ _ q13 q50 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q128 := Oom.fuse_cancel _ _ _ _ _ _ q127 q96 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q129 := Oom.fuse_both _ _ _ _ _ _ q128 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q130 := Oom.fuse_pos _ _ _ _ _ _ q129 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q126)
                             have q131 := Oom.fuse_neg _ _ _ _ _ _ q102 rfl rfl rfl false false q130
                             have q132 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q98 q131)
                             have q133 := Oom.fuse_cancel _ _ _ _ _ _ q127 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q135 := Oom.fuse_pos _ _ _ _ _ _ q134 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q132
                             have q136 := Oom.fuse_neg _ _ _ _ _ _ q94 rfl rfl rfl false false q135
                             have q137 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q83 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q136
                             have q138 := Oom.fuse_cancel _ _ _ _ _ _ q13 q50 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                             have q139 := Oom.fuse_cancel _ _ _ _ _ _ q138 q83 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q140 := Oom.fuse_both _ _ _ _ _ _ q139 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q141 := Oom.fuse_pos _ _ _ _ _ _ q140 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q137)
                             have q142 := Oom.fuse_neg _ _ _ _ _ _ q89 rfl rfl rfl false false q141
                             have q143 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q85 q142)
                             have q144 := Oom.fuse_pos _ _ _ _ _ _ q64 rfl rfl rfl true _ q81 q143
                             let q146 := Oom.V (shield 1000000000000000000 * c.S)
                             have q148 := fun (q145 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) q146 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q146 q6 _ _ rfl) q145)
                             have q149 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                             have q150 := Oom.fuse_left _ _ _ _ _ _ q149 q146 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q151 := Oom.fuse_cancel _ _ _ _ _ _ q150 q6 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q152 := Oom.fuse_both _ _ _ _ _ _ q151 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q153 := Oom.fuse_right _ _ _ _ _ _ q90 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q154 := Oom.fuse_left _ _ _ _ _ _ q153 (Oom.V c.S) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                             have q155 := Oom.fuse_cancel _ _ _ _ _ _ q154 q146 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q156 := Oom.fuse_both _ _ _ _ _ _ q155 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q158 := Oom.V (shield 1000000000000000000 * c.dS)
                             have q160 := fun (q157 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.S) (Oom.dot (Int.negSucc 0) q158 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c)
                               (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q158 _ _ _ rfl) q157)
                             have q161 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                             have q162 := Oom.fuse_left _ _ _ _ _ _ q161 q158 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q163 := Oom.fuse_cancel _ _ _ _ _ _ q162 (Oom.V c.S) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q164 := Oom.fuse_both _ _ _ _ _ _ q163 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q165 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                             have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q158 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q168 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q158 (Oom.dot (Int.negSucc 999999999999999999) q4 Oom.dotZ))) (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000
                               (shield_eq 1000000000000000000))
                             have q169 := Oom.fuse_pos _ _ _ _ _ _ q167 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q168
                             have q170 := Oom.fuse_neg _ _ _ _ _ _ q164 rfl rfl rfl false false q169
                             have q171 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q160 q170)
                             have q172 := Oom.fuse_cancel _ _ _ _ _ _ q165 (Oom.V c.S) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q174 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q171
                             have q175 := Oom.fuse_neg _ _ _ _ _ _ q156 rfl rfl rfl false false q174
                             have q176 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q146 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.S) Oom.dotZ)))) _
                               (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q175
                             have q177 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                             have q178 := Oom.fuse_cancel _ _ _ _ _ _ q177 q146 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q176)
                             have q181 := Oom.fuse_neg _ _ _ _ _ _ q152 rfl rfl rfl false false q180
                             have q182 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q148 q181)
                             have q183 := Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl true _ q144 q182
                             have q184 := Oom.fuse_right _ _ _ _ _ _ q3 q50 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q185 := Oom.L (2 ^ c.M)
                             have q186 := Oom.fuse_left _ _ _ _ _ _ q184 q185 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q187 := Oom.fuse_cancel _ _ _ _ _ _ q186 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q188 := Oom.fuse_both _ _ _ _ _ _ q187 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q189 := Oom.fuse_cancel _ _ _ _ _ _ q13 q50 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q190 := Oom.fuse_cancel _ _ _ _ _ _ q189 q185 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q191 := Oom.fuse_both _ _ _ _ _ _ q190 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q192 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q185 (Oom.dot (Int.ofNat 1) q50 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M)))
                             have q193 := Oom.fuse_pos _ _ _ _ _ _ q191 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q192
                             have q194 := Oom.fuse_neg _ _ _ _ _ _ q188 rfl rfl rfl false false q193
                             have q195 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q45 (Oom.dot (Int.ofNat 1) q185 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q194
                             have q196 := Oom.fuse_pos _ _ _ _ _ _ q54 rfl rfl rfl true _ q183 (Oom.FM.Forward.toHolds _ _ q195)
                             have q197 := Oom.fuse_right _ _ _ _ _ _ q5 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q198 := Oom.L (tally fun (i : f.D.ty × Bool) => width (Vec f.n × Vec (lo c)))
                             have q199 := Oom.fuse_left _ _ _ _ _ _ q197 q198 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q47 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             let q203 := Nat.card (f.D.ty × Bool)
                             let q204 := peak fun (i : f.D.ty × Bool) => width (Vec f.n × Vec (lo c))
                             let q205 := Oom.L (q203 * q204)
                             let q206 := Oom.L q204
                             let q207 := Oom.L q203
                             let q208 := Oom.dot (Int.ofNat 1) q207 Oom.dotZ
                             have q211 := fun (q202 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q205 (Oom.dot (Int.ofNat 1) q206 q208)))) (q209 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q205 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q203 q204 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q205 _ _ _ (@Oom.Order.step _ _ q207 q206 _ q208 rfl) rfl) q202) q209
                             have q212 := Oom.fuse_left _ _ _ _ _ _ q197 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q213 := Oom.fuse_left _ _ _ _ _ _ q212 q206 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 q205 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q216 := Oom.fuse_left _ _ _ _ _ _ q14 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q217 := Oom.fuse_left _ _ _ _ _ _ q216 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q218 := Oom.fuse_cancel _ _ _ _ _ _ q217 q206 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q219 := Oom.fuse_both _ _ _ _ _ _ q218 Oom.dotU (Int.negSucc 5) (Int.ofNat 5) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q220 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Nat.card_prod f.D.ty Bool))
                             have q221 := Oom.fuse_right _ _ _ _ _ _ q3 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q222 := Oom.L (Nat.card f.D.ty * Nat.card Bool)
                             have q223 := Oom.fuse_left _ _ _ _ _ _ q221 q222 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q224 := Oom.fuse_cancel _ _ _ _ _ _ q223 q207 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q225 := Oom.fuse_both _ _ _ _ _ _ q224 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             let q227 := Oom.L (Nat.card f.D.ty)
                             have q229 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.card f.D.ty * Nat.card Bool))
                             have q231 := fun (q226 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q222 (Oom.dot (Int.ofNat 1) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) q227 Oom.dotZ)))))
                               (q228 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q222 Oom.dotZ))) => And.left q229 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q222 _ _ _
                               (@Oom.Order.step _ _ q227 _ _ _ rfl) rfl) q226) q228
                             have q232 := Oom.fuse_left _ _ _ _ _ _ q221 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q233 := Oom.fuse_left _ _ _ _ _ _ q232 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q234 := Oom.fuse_cancel _ _ _ _ _ _ q233 q222 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q235 := Oom.fuse_both _ _ _ _ _ _ q234 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q236 := Oom.fuse_left _ _ _ _ _ _ q13 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q237 := Oom.fuse_left _ _ _ _ _ _ q236 q227 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q238 := Oom.fuse_cancel _ _ _ _ _ _ q237 (Oom.L (Nat.card Bool)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q239 := Oom.fuse_both _ _ _ _ _ _ q238 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q240 := Oom.fuse_cancel _ _ _ _ _ _ q13 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q227 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q243 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q227 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (@Format.dirs c f))
                             have q244 := Oom.fuse_pos _ _ _ _ _ _ q242 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q243
                             have q245 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ Oom.card_bool)
                             have q246 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 (Oom.L (Nat.card Bool)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q249 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q250 := Oom.fuse_both _ _ _ _ _ _ q249 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q251 := Oom.fuse_pos _ _ _ _ _ _ q250 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 rfl 1 (@Eq.refl Bool true)))
                             have q252 := Oom.fuse_neg _ _ _ _ _ _ q248 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q251
                             have q253 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.card Bool)) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ q245 q252
                             have q254 := Oom.fuse_pos _ _ _ _ _ _ q239 rfl rfl rfl true _ q244 (Oom.FM.Forward.toHolds _ _ q253)
                             have q255 := Oom.fuse_neg _ _ _ _ _ _ q235 rfl rfl rfl false false q254
                             have q256 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
                             have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                             have q261 := fun (q259 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q45 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                               (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q45 _ _ rfl) q259)
                             have q262 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q263 := Oom.fuse_cancel _ _ _ _ _ _ q262 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q264 := Oom.fuse_both _ _ _ _ _ _ q263 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                             have q265 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                             have q267 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                             have q268 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q267
                             have q269 := Oom.fuse_pos _ _ _ _ _ _ q266 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q268
                             have q270 := Oom.fuse_neg _ _ _ _ _ _ q264 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q269
                             have q271 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q261 q270)
                             have q272 := Oom.fuse_pos _ _ _ _ _ _ q258 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q271
                             have q273 := Oom.fuse_cancel _ _ _ _ _ _ q221 q222 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q274 := Oom.fuse_both _ _ _ _ _ _ q273 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                             have q275 := Oom.fuse_neg _ _ _ _ _ _ q274 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
                             have q276 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q231 q255 q275)
                             have q277 := Oom.fuse_cancel _ _ _ _ _ _ q240 q222 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q278 := Oom.fuse_both _ _ _ _ _ _ q277 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q279 := Oom.fuse_pos _ _ _ _ _ _ q278 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q276
                             have q280 := Oom.fuse_neg _ _ _ _ _ _ q225 rfl rfl rfl false false q279
                             have q281 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q207 (Oom.dot (Int.ofNat 1) q222 Oom.dotZ)))) _ q220 q280
                             have q282 := Oom.fuse_cancel _ _ _ _ _ _ q240 q207 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                             have q284 := Oom.fuse_pos _ _ _ _ _ _ q283 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q281)
                             have q286 := fun (q285 : f.D.ty × Bool) => Nat.le_refl (width (Vec f.n × Vec (lo c)))
                             let q287 := width (Vec (lo c))
                             let q288 := width (Vec f.n) + q287
                             have q289 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q288))
                             have q290 := Oom.fuse_both _ _ _ _ _ _ q13 q4 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q291 := Oom.fuse_right _ _ _ _ _ _ q290 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q292 := Oom.fuse_right _ _ _ _ _ _ q291 (Oom.L 20) (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q293 := Oom.L (width (Vec f.n))
                             have q294 := Oom.fuse_cancel _ _ _ _ _ _ q292 q293 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q295 := Oom.fuse_both _ _ _ _ _ _ q294 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) rfl
                             have q296 := Oom.fuse_left _ _ _ _ _ _ q13 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q297 := Oom.fuse_left _ _ _ _ _ _ q296 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 (Oom.L 20) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 3) (Int.ofNat 5) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q300 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 999999999999999999999999999999999999999999999999999999) (Int.ofNat 999999999999999999999999999999999999999999999999999998999999999999999999)
                             have q301 := Oom.fuse_cancel _ _ _ _ _ _ q300 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q302 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999998999999999999999998)
                             have q303 := Oom.fuse_both _ _ _ _ _ _ q301 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q302
                             have q304 := Oom.fuse_pos _ _ _ _ _ _ q303 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q305 := Oom.fuse_both _ _ _ _ _ _ q13 q50 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999998) rfl
                             have q306 := Oom.fuse_cancel _ _ _ _ _ _ q305 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q307 := Oom.fuse_both _ _ _ _ _ _ q306 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q308 := Oom.fuse_pos _ _ _ _ _ _ q307 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q304 q143
                             have q309 := Oom.fuse_left _ _ _ _ _ _ q51 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q312 := Oom.fuse_pos _ _ _ _ _ _ q311 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q308 (Oom.FM.Forward.toHolds _ _ q195)
                             have q313 := Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl true _ q312 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 20 rfl 5 (@Eq.refl Bool true)))
                             have q314 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Circuit.width_vec f.n))
                             have q315 := Oom.fuse_right _ _ _ _ _ _ q3 q4 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q316 := Oom.fuse_right _ _ _ _ _ _ q315 q45 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q317 := Oom.fuse_right _ _ _ _ _ _ q316 (Oom.L 20) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q318 := Oom.fuse_left _ _ _ _ _ _ q317 (Oom.L f.n) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q293 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q320 := Oom.fuse_both _ _ _ _ _ _ q319 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q321 := Oom.fuse_cancel _ _ _ _ _ _ q13 q4 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q324 := Oom.fuse_cancel _ _ _ _ _ _ q323 (Oom.L f.n) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q325 := Oom.fuse_both _ _ _ _ _ _ q324 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             let q326 := 20 * c.dp
                             have q327 := Oom.Laws.L_leRow _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ q326))
                             let q329 := Oom.L q326
                             let q330 := Oom.L c.dp
                             have q333 := fun (q328 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329 (Oom.dot (Int.ofNat 1) q330 (Oom.dot (Int.ofNat 1) (Oom.L 20) Oom.dotZ))))) (q331 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q329 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q326)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q329 _ _ _
                               (@Oom.Order.step _ _ _ q330 _ _ rfl) rfl) q328) q331
                             have q334 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.L 20) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q335 := Oom.fuse_left _ _ _ _ _ _ q334 q330 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q329 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q338 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dp_eq c))
                             let q340 := Oom.L (c.M * c.S)
                             let q341 := Oom.L c.S
                             have q343 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.M * c.S))
                             have q345 := fun (q339 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q340 (Oom.dot (Int.ofNat 1) q341 (Oom.dot (Int.ofNat 1) q45 Oom.dotZ))))) (q342 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q340 Oom.dotZ))) => And.left q343 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q340 _ _ _ (@Oom.Order.step _ _ q45 q341 _ _ rfl) rfl) q339) q342
                             have q346 := Oom.fuse_cancel _ _ _ _ _ _ q315 q45 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q347 := Oom.fuse_left _ _ _ _ _ _ q346 q341 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q340 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q350 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.S_eq c))
                             let q351 := Oom.L (2 ^ c.dS)
                             have q352 := Oom.fuse_left _ _ _ _ _ _ q315 q351 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q353 := Oom.fuse_cancel _ _ _ _ _ _ q352 q341 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q354 := Oom.fuse_both _ _ _ _ _ _ q353 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q355 := Oom.fuse_cancel _ _ _ _ _ _ q321 q351 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q356 := Oom.fuse_both _ _ _ _ _ _ q355 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q357 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q351 (Oom.dot (Int.ofNat 1) q4 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dS)))
                             have q358 := Oom.fuse_pos _ _ _ _ _ _ q356 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q357
                             have q359 := Oom.fuse_neg _ _ _ _ _ _ q354 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q358
                             have q360 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q341 (Oom.dot (Int.ofNat 1) q351 Oom.dotZ)))) _ q350 q359
                             have q361 := Oom.fuse_cancel _ _ _ _ _ _ q321 q341 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q362 := Oom.fuse_both _ _ _ _ _ _ q361 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q363 := Oom.fuse_pos _ _ _ _ _ _ q362 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q360)
                             have q364 := Oom.fuse_neg _ _ _ _ _ _ q349 rfl rfl rfl false false q363
                             have q365 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 20)
                             have q366 := Oom.fuse_right _ _ _ _ _ _ q365 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 49999999999999999999999999999999999999999999999999999) rfl
                             have q367 := Oom.fuse_cancel _ _ _ _ _ _ q366 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q368 := Oom.fuse_both _ _ _ _ _ _ q367 Oom.dotU (Int.negSucc 59) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 59))
                             have q369 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 50000000000000000000000000000000000000000000000000000) (Int.ofNat 50000000000000000000000000000000000000000000000000000000000000000000003)
                             have q370 := Oom.fuse_cancel _ _ _ _ _ _ q369 q50 (Int.negSucc 49999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q371 := @Eq.refl ℤ (Int.negSucc 50000000000000000000000000000000000000000000000000000000000000000000002)
                             have q372 := Oom.fuse_both _ _ _ _ _ _ q370 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q371
                             have q373 := Oom.fuse_pos _ _ _ _ _ _ q372 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q374 := Oom.fuse_pos _ _ _ _ _ _ q368 rfl rfl rfl true _ q373 q143
                             have q375 := Oom.fuse_cancel _ _ _ _ _ _ q296 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q376 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                             have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q374 q271
                             have q378 := Oom.fuse_cancel _ _ _ _ _ _ q316 q340 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q379 := Oom.fuse_both _ _ _ _ _ _ q378 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q380 := Oom.fuse_neg _ _ _ _ _ _ q379 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q377
                             have q381 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q345 q364 q380)
                             have q382 := Oom.fuse_cancel _ _ _ _ _ _ q322 q340 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q383 := Oom.fuse_both _ _ _ _ _ _ q382 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q384 := Oom.fuse_pos _ _ _ _ _ _ q383 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q381
                             have q385 := Oom.fuse_left _ _ _ _ _ _ q316 q340 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q386 := Oom.fuse_cancel _ _ _ _ _ _ q385 q330 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q387 := Oom.fuse_both _ _ _ _ _ _ q386 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q388 := Oom.fuse_neg _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q384
                             have q389 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q330 (Oom.dot (Int.ofNat 1) q340 Oom.dotZ)))) _ q338 q388
                             have q390 := Oom.fuse_cancel _ _ _ _ _ _ q322 q330 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q389)
                             have q393 := Oom.fuse_neg _ _ _ _ _ _ q337 rfl rfl rfl false false q392
                             have q394 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 64)
                             have q395 := Oom.fuse_right _ _ _ _ _ _ q394 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 15624999999999999999999999999999999999999999999999999) rfl
                             have q396 := Oom.fuse_cancel _ _ _ _ _ _ q395 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q397 := Oom.fuse_both _ _ _ _ _ _ q396 Oom.dotU (Int.negSucc 63) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 63))
                             have q398 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 15625000000000000000000000000000000000000000000000000) (Int.ofNat 15625000000000000000000000000000000000000000000000000000000000000000001)
                             have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q50 (Int.negSucc 15624999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q400 := @Eq.refl ℤ (Int.negSucc 15625000000000000000000000000000000000000000000000000000000000000000000)
                             have q401 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q400
                             have q402 := Oom.fuse_pos _ _ _ _ _ _ q401 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q403 := Oom.fuse_pos _ _ _ _ _ _ q397 rfl rfl rfl true _ q402 q143
                             have q404 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 4) (Int.negSucc 58) (Int.negSucc 63) rfl
                             have q405 := Oom.fuse_pos _ _ _ _ _ _ q404 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q403 q271
                             have q406 := Oom.fuse_left _ _ _ _ _ _ q296 q45 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 (Oom.L 20) (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.negSucc 0) (Int.negSucc 3) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q409 := Oom.Laws.L_num_lo _ _ (@Eq.refl ℕ 20) 4 (@Eq.refl Bool true)
                             have q410 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 3) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 20) Oom.dotZ)) q409
                             have q411 := Oom.fuse_pos _ _ _ _ _ _ q408 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q405 q410
                             have q412 := Oom.fuse_cancel _ _ _ _ _ _ q317 q329 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q414 := Oom.fuse_neg _ _ _ _ _ _ q413 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q411
                             have q415 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q333 q393 q414)
                             have q416 := Oom.fuse_cancel _ _ _ _ _ _ q323 q329 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q417 := Oom.fuse_both _ _ _ _ _ _ q416 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q418 := Oom.fuse_pos _ _ _ _ _ _ q417 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q415
                             have q419 := Oom.fuse_left _ _ _ _ _ _ q317 q329 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q420 := Oom.fuse_cancel _ _ _ _ _ _ q419 (Oom.L (hi c)) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q421 := Oom.fuse_both _ _ _ _ _ _ q420 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q422 := Oom.fuse_neg _ _ _ _ _ _ q421 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q418
                             have q423 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (hi c)) (Oom.dot (Int.ofNat 1) q329 Oom.dotZ)))) _ q327 q422
                             have q424 := Oom.fuse_cancel _ _ _ _ _ _ q323 (Oom.L (hi c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q425 := Oom.fuse_both _ _ _ _ _ _ q424 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q426 := Oom.fuse_pos _ _ _ _ _ _ q425 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q423)
                             have q427 := Oom.fuse_left _ _ _ _ _ _ q317 (Oom.L (hi c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q428 := Oom.fuse_cancel _ _ _ _ _ _ q427 (Oom.L f.n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q429 := Oom.fuse_both _ _ _ _ _ _ q428 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q430 := Oom.fuse_neg _ _ _ _ _ _ q429 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q426
                             have q431 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L f.n) (Oom.dot (Int.ofNat 1) (Oom.L (hi c)) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _
                               (@Format.high c f)) q430
                             have q432 := Oom.fuse_pos _ _ _ _ _ _ q325 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q431)
                             have q433 := Oom.fuse_neg _ _ _ _ _ _ q320 rfl rfl rfl false false q432
                             have q434 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q293 (Oom.dot (Int.ofNat 1) (Oom.L f.n) Oom.dotZ)))) _ q314 q433
                             have q435 := Oom.fuse_pos _ _ _ _ _ _ q295 rfl rfl rfl true _ q313 (Oom.FM.Forward.toHolds _ _ q434)
                             have q436 := Oom.fuse_left _ _ _ _ _ _ q5 q293 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q437 := Oom.L q288
                             have q438 := Oom.fuse_cancel _ _ _ _ _ _ q436 q437 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q440 := Oom.fuse_neg _ _ _ _ _ _ q439 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q435
                             have q441 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Circuit.width_vec (lo c)))
                             let q442 := c.dH - hi c
                             have q443 := Oom.Laws.L_sub_up _ _ _ (@Eq.refl ℕ (q442 - block c))
                             have q444 := And.left (Oom.Laws.L_sub_up _ _ _ (@Eq.refl ℕ q442))
                             have q445 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dH_eq c))
                             let q447 := Oom.L (10 * c.dJ)
                             have q449 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (10 * c.dJ))
                             have q451 := fun (q446 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) (Oom.L 10) Oom.dotZ))))) (q448 : Oom.Miss false
                               (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 Oom.dotZ))) => And.left q449 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q447 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q446) q448
                             have q452 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q453 := Oom.fuse_left _ _ _ _ _ _ q452 (Oom.L c.dJ) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 q447 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q456 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.dJ_eq c))
                             have q457 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.S ^ 2)) _ (@Eq.refl ℕ 2) (@Eq.refl Bool true)
                             have q458 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 2)
                             have q459 := Oom.fuse_right _ _ _ _ _ _ q458 q4 (Int.ofNat 2) (Int.negSucc 0) rfl
                             have q460 := Oom.fuse_left _ _ _ _ _ _ q459 q341 (Int.ofNat 2) (Int.ofNat 1) rfl
                             let q461 := Oom.L (c.S ^ 2)
                             have q462 := Oom.fuse_cancel _ _ _ _ _ _ q460 q461 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q463 := Oom.fuse_both _ _ _ _ _ _ q462 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q464 := Oom.fuse_neg _ _ _ _ _ _ q463 rfl rfl rfl false false q363
                             have q465 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 1)
                             have q466 := Oom.fuse_right _ _ _ _ _ _ q465 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 1999999999999999999999999999999999999999999999999999999) rfl
                             have q467 := Oom.fuse_cancel _ _ _ _ _ _ q466 q4 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q468 := Oom.fuse_both _ _ _ _ _ _ q467 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q469 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2000000000000000000000000000000000000000000000000000000) (Int.ofNat 2000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q470 := Oom.fuse_cancel _ _ _ _ _ _ q469 q50 (Int.negSucc 1999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q471 := @Eq.refl ℤ (Int.negSucc 2000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q472 := Oom.fuse_both _ _ _ _ _ _ q470 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q471
                             have q473 := Oom.fuse_pos _ _ _ _ _ _ q472 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q474 := Oom.fuse_pos _ _ _ _ _ _ q468 rfl rfl rfl true _ q473 q143
                             have q475 := Oom.fuse_cancel _ _ _ _ _ _ q5 q461 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q476 := Oom.fuse_both _ _ _ _ _ _ q475 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q477 := Oom.fuse_neg _ _ _ _ _ _ q476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q474
                             have q478 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q461 (Oom.dot (Int.ofNat 2) q341 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q461 Oom.dotZ))) _ q457 q464 q477
                             have q479 := Oom.fuse_cancel _ _ _ _ _ _ q14 q461 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q480 := Oom.fuse_both _ _ _ _ _ _ q479 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q481 := Oom.fuse_pos _ _ _ _ _ _ q480 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q478)
                             have q482 := Oom.fuse_left _ _ _ _ _ _ q5 q461 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 (Oom.L c.dJ) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q484 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q485 := Oom.fuse_neg _ _ _ _ _ _ q484 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q481
                             have q486 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dJ) (Oom.dot (Int.ofNat 1) q461 Oom.dotZ)))) _ q456 q485
                             have q487 := Oom.fuse_left _ _ _ _ _ _ q14 (Oom.L 10) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q488 := Oom.fuse_cancel _ _ _ _ _ _ q487 (Oom.L c.dJ) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q489 := Oom.fuse_both _ _ _ _ _ _ q488 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q490 := Oom.fuse_cancel _ _ _ _ _ _ q13 (Oom.L 10) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 10 rfl 4 (@Eq.refl Bool true)))
                             have q493 := Oom.fuse_pos _ _ _ _ _ _ q489 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q492 (Oom.FM.Forward.toHolds _ _ q486)
                             have q494 := Oom.fuse_neg _ _ _ _ _ _ q455 rfl rfl rfl false false q493
                             have q495 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 2) (Int.ofNat 5)
                             have q496 := Oom.fuse_right _ _ _ _ _ _ q495 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 399999999999999999999999999999999999999999999999999999) rfl
                             have q497 := Oom.fuse_cancel _ _ _ _ _ _ q496 q4 (Int.negSucc 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q498 := Oom.fuse_both _ _ _ _ _ _ q497 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 4))
                             have q499 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400000000000000000000000000000000000000000000000000000) (Int.ofNat 400000000000000000000000000000000000000000000000000000000000000000000001)
                             have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q50 (Int.negSucc 399999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q501 := @Eq.refl ℤ (Int.negSucc 400000000000000000000000000000000000000000000000000000000000000000000000)
                             have q502 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q501
                             have q503 := Oom.fuse_pos _ _ _ _ _ _ q502 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q504 := Oom.fuse_pos _ _ _ _ _ _ q498 rfl rfl rfl true _ q503 q143
                             have q505 := Oom.fuse_cancel _ _ _ _ _ _ q5 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.negSucc 0) (Int.ofNat 4) (Int.negSucc 4) rfl
                             have q507 := Oom.fuse_neg _ _ _ _ _ _ q506 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q504
                             have q508 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q451 q494 q507)
                             have q509 := Oom.fuse_cancel _ _ _ _ _ _ q14 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q510 := Oom.fuse_both _ _ _ _ _ _ q509 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q511 := Oom.fuse_pos _ _ _ _ _ _ q510 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q508
                             have q512 := Oom.fuse_left _ _ _ _ _ _ q5 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q513 := Oom.fuse_cancel _ _ _ _ _ _ q512 (Oom.L c.dH) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q514 := Oom.fuse_both _ _ _ _ _ _ q513 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q515 := Oom.fuse_neg _ _ _ _ _ _ q514 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q511
                             have q516 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.dH) (Oom.dot (Int.ofNat 1) q447 Oom.dotZ)))) _ q445 q515
                             have q517 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L c.dH) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q518 := Oom.fuse_both _ _ _ _ _ _ q517 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q519 := Oom.fuse_pos _ _ _ _ _ _ q518 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q516)
                             have q520 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L c.dH) (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q521 := Oom.L q442
                             have q522 := Oom.fuse_cancel _ _ _ _ _ _ q520 q521 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q523 := Oom.fuse_both _ _ _ _ _ _ q522 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q524 := Oom.fuse_neg _ _ _ _ _ _ q523 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q519
                             have q525 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q521 (Oom.dot (Int.ofNat 1) (Oom.L c.dH) Oom.dotZ)))) _ q444 q524
                             have q526 := Oom.fuse_cancel _ _ _ _ _ _ q14 q521 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q528 := Oom.fuse_pos _ _ _ _ _ _ q527 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q525)
                             have q529 := Oom.fuse_left _ _ _ _ _ _ q5 q521 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q530 := Oom.L (q442 - block c)
                             have q531 := Oom.fuse_cancel _ _ _ _ _ _ q529 q530 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q532 := Oom.fuse_both _ _ _ _ _ _ q531 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q533 := Oom.fuse_neg _ _ _ _ _ _ q532 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
                             have q534 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q530 (Oom.dot (Int.ofNat 1) q521 Oom.dotZ)))) _ (And.left q443) q533
                             have q535 := Oom.fuse_cancel _ _ _ _ _ _ q14 q530 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q536 := Oom.fuse_both _ _ _ _ _ _ q535 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q537 := Oom.fuse_pos _ _ _ _ _ _ q536 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q534)
                             have q538 := Oom.fuse_left _ _ _ _ _ _ q5 q530 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q539 := Oom.fuse_cancel _ _ _ _ _ _ q538 (Oom.L (lo c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q540 := Oom.fuse_both _ _ _ _ _ _ q539 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q541 := Oom.fuse_neg _ _ _ _ _ _ q540 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q537
                             have q542 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (lo c)) (Oom.dot (Int.ofNat 1) q530 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                               (@Oom.eq_le _ _ rfl)) q541
                             have q543 := Oom.fuse_cancel _ _ _ _ _ _ q14 (Oom.L (lo c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q544 := Oom.fuse_both _ _ _ _ _ _ q543 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q545 := Oom.fuse_pos _ _ _ _ _ _ q544 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q542)
                             have q546 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L (lo c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q547 := Oom.L q287
                             have q548 := Oom.fuse_cancel _ _ _ _ _ _ q546 q547 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 0) (Int.ofNat 4) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q550 := Oom.fuse_neg _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q545
                             have q551 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q547 (Oom.dot (Int.ofNat 1) (Oom.L (lo c)) Oom.dotZ)))) _ q441 q550
                             have q552 := Oom.fuse_cancel _ _ _ _ _ _ q14 q547 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q553 := Oom.fuse_both _ _ _ _ _ _ q552 Oom.dotU (Int.negSucc 3) (Int.ofNat 4) (Int.ofNat 0) rfl
                             have q554 := Oom.fuse_pos _ _ _ _ _ _ q553 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q551)
                             have q555 := Oom.fuse_left _ _ _ _ _ _ q5 q547 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q556 := Oom.fuse_cancel _ _ _ _ _ _ q555 q437 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q557 := Oom.fuse_both _ _ _ _ _ _ q556 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q558 := Oom.fuse_neg _ _ _ _ _ _ q557 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q554
                             let q559 := Oom.dot (Int.ofNat 1) q547 Oom.dotZ
                             have q560 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q437 (Oom.dot (Int.ofNat 1) q293 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q437 q559))) _ q289 q440 q558
                             have q561 := Oom.fuse_cancel _ _ _ _ _ _ q14 q437 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                             have q563 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q560)
                             have q564 := Oom.fuse_left _ _ _ _ _ _ q5 q437 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q565 := Oom.L (width (Vec f.n × Vec (lo c)))
                             have q566 := Oom.fuse_cancel _ _ _ _ _ _ q564 q565 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q567 := Oom.fuse_both _ _ _ _ _ _ q566 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q568 := Oom.fuse_neg _ _ _ _ _ _ q567 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q563
                             have q569 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q565 (Oom.dot (Int.ofNat 1) q437 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                               (@width_prod _ _ _ _ q22 (@instFinitePinForall _ _ _ q23 q25)))) q568
                             have q570 := Oom.fuse_cancel _ _ _ _ _ _ q14 q565 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q571 := Oom.fuse_both _ _ _ _ _ _ q570 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                             have q572 := Oom.fuse_pos _ _ _ _ _ _ q571 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q569)
                             have q573 := Oom.fuse_left _ _ _ _ _ _ q5 q565 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q574 := Oom.fuse_cancel _ _ _ _ _ _ q573 q206 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q575 := Oom.fuse_both _ _ _ _ _ _ q574 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q576 := Oom.fuse_neg _ _ _ _ _ _ q575 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q572
                             have q577 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q206 (Oom.dot (Int.ofNat 1) q565 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q286)) q576
                             have q578 := Oom.fuse_pos _ _ _ _ _ _ q219 rfl rfl rfl true _ q284 (Oom.FM.Forward.toHolds _ _ q577)
                             have q579 := Oom.fuse_neg _ _ _ _ _ _ q215 rfl rfl rfl false false q578
                             have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                             have q581 := Oom.fuse_left _ _ _ _ _ _ q580 q4 (Int.negSucc 1) (Int.negSucc 0) rfl
                             have q582 := Oom.fuse_cancel _ _ _ _ _ _ q581 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q583 := Oom.fuse_both _ _ _ _ _ _ q582 Oom.dotU (Int.negSucc 6) (Int.negSucc 58) (Int.negSucc 32) rfl
                             have q584 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000033)
                             have q585 := Oom.fuse_cancel _ _ _ _ _ _ q584 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q586 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000032)
                             have q587 := Oom.fuse_both _ _ _ _ _ _ q585 Oom.dotU (Int.negSucc 32) (Int.negSucc 999999999999999999) (Int.negSucc 0) q586
                             have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q589 := Oom.fuse_right _ _ _ _ _ _ q13 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                             have q590 := Oom.fuse_cancel _ _ _ _ _ _ q589 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q591 := Oom.fuse_both _ _ _ _ _ _ q590 Oom.dotU (Int.negSucc 32) (Int.ofNat 0) (Int.negSucc 32) (@Eq.refl ℤ (Int.negSucc 32))
                             have q592 := Oom.fuse_pos _ _ _ _ _ _ q591 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q588 q143
                             have q593 := Oom.fuse_pos _ _ _ _ _ _ q583 rfl rfl rfl true _ q592 q271
                             have q594 := Oom.fuse_cancel _ _ _ _ _ _ q197 q205 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q595 := Oom.fuse_both _ _ _ _ _ _ q594 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q596 := Oom.fuse_neg _ _ _ _ _ _ q595 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q593
                             have q597 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q211 q579 q596)
                             have q598 := Oom.fuse_cancel _ _ _ _ _ _ q14 q45 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q599 := Oom.fuse_cancel _ _ _ _ _ _ q598 q205 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q600 := Oom.fuse_both _ _ _ _ _ _ q599 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q601 := Oom.fuse_pos _ _ _ _ _ _ q600 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q597
                             have q602 := Oom.fuse_left _ _ _ _ _ _ q197 q205 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q603 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => width (Vec f.n × Vec (lo c))))
                             have q604 := Oom.fuse_cancel _ _ _ _ _ _ q602 q603 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q605 := Oom.fuse_both _ _ _ _ _ _ q604 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q606 := Oom.fuse_neg _ _ _ _ _ _ q605 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q601
                             have q607 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => width (Vec f.n × Vec (lo c)))
                             have q608 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q603 (Oom.dot (Int.ofNat 1) q205 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q607) q606
                             have q609 := Oom.fuse_cancel _ _ _ _ _ _ q598 q603 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q610 := Oom.fuse_both _ _ _ _ _ _ q609 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q611 := Oom.fuse_pos _ _ _ _ _ _ q610 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q608)
                             have q612 := Oom.fuse_left _ _ _ _ _ _ q197 q603 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q613 := Oom.fuse_cancel _ _ _ _ _ _ q612 q198 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q614 := Oom.fuse_both _ _ _ _ _ _ q613 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q615 := Oom.fuse_neg _ _ _ _ _ _ q614 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q611
                             have q616 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q198 (Oom.dot (Int.ofNat 1) q603 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q615
                             have q617 := Oom.fuse_cancel _ _ _ _ _ _ q598 q198 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q618 := Oom.fuse_both _ _ _ _ _ _ q617 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q619 := Oom.fuse_pos _ _ _ _ _ _ q618 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q616)
                             have q620 := Oom.fuse_neg _ _ _ _ _ _ q201 rfl rfl rfl false false q619
                             have q621 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q47 (Oom.dot (Int.ofNat 1) q198 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q40 _ (@Oom.eq_le q40 _
                               (@width_pi _ _ _ q18 (fun (q19 : f.D.ty × Bool) => q26)))) q620
                             have q622 := Oom.fuse_pos _ _ _ _ _ _ q49 rfl rfl rfl true _ q196 (Oom.FM.Forward.toHolds _ _ q621)
                             have q623 := Oom.fuse_left _ _ _ _ _ _ q7 q47 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q624 := Oom.L q42
                             have q625 := Oom.fuse_cancel _ _ _ _ _ _ q623 q624 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q626 := Oom.fuse_both _ _ _ _ _ _ q625 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q627 := Oom.fuse_neg _ _ _ _ _ _ q626 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q622
                             let q628 := width (Vec f.n × f.J.ty → Option (Vec (lo c)))
                             let q629 := width (f.D.ty × Bool → Fin (limit c))
                             let q630 := q628 + q629
                             have q631 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q630))
                             let q633 := width (Option (Vec (lo c)))
                             let q634 := peak fun (i : Vec f.n × f.J.ty) => q633
                             let q635 := Oom.L (Nat.card (Vec f.n × f.J.ty) * q634)
                             let q636 := Oom.L q634
                             let q637 := Oom.L (Nat.card (Vec f.n × f.J.ty))
                             have q640 := fun (q632 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q635 (Oom.dot (Int.ofNat 1) q636 (Oom.dot (Int.ofNat 1) q637 Oom.dotZ))))) (q638 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q635 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ q634 _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q635 _ _ _
                               (@Oom.Order.step _ _ q637 q636 _ _ rfl) rfl) q632) q638
                             have q641 := Oom.fuse_left _ _ _ _ _ _ q7 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q642 := Oom.fuse_left _ _ _ _ _ _ q641 q636 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q643 := Oom.fuse_cancel _ _ _ _ _ _ q642 q635 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q644 := Oom.fuse_both _ _ _ _ _ _ q643 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q645 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 21) (Int.negSucc 20) rfl
                             let q646 := Oom.L (Nat.card (Vec f.n) * Nat.card f.J.ty)
                             have q647 := Oom.fuse_left _ _ _ _ _ _ q645 q646 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q648 := Oom.fuse_cancel _ _ _ _ _ _ q647 q637 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q649 := Oom.fuse_both _ _ _ _ _ _ q648 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q651 := Oom.L (Nat.card f.J.ty)
                             let q652 := Oom.L (Nat.card (Vec f.n))
                             have q655 := fun (q650 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 (Oom.dot (Int.ofNat 1) q651 (Oom.dot (Int.ofNat 1) q652 Oom.dotZ))))) (q653 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q646 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up _ _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q646 _ _ _
                               (@Oom.Order.step _ _ q652 q651 _ _ rfl) rfl) q650) q653
                             have q656 := Oom.fuse_left _ _ _ _ _ _ q645 q652 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q657 := Oom.fuse_left _ _ _ _ _ _ q656 q651 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q658 := Oom.fuse_cancel _ _ _ _ _ _ q657 q646 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q659 := Oom.fuse_both _ _ _ _ _ _ q658 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q660 := Oom.fuse_both _ _ _ _ _ _ q13 q6 (Int.negSucc 20) (Int.ofNat 1) (Int.negSucc 19) rfl
                             have q661 := Oom.fuse_left _ _ _ _ _ _ q660 q652 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q662 := Oom.fuse_cancel _ _ _ _ _ _ q661 q651 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q663 := Oom.fuse_both _ _ _ _ _ _ q662 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q664 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (card_vector f.n))
                             have q665 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 20) (Int.negSucc 19) rfl
                             let q666 := Oom.L (2 ^ f.n)
                             have q667 := Oom.fuse_left _ _ _ _ _ _ q665 q666 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q668 := Oom.fuse_cancel _ _ _ _ _ _ q667 q652 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q669 := Oom.fuse_both _ _ _ _ _ _ q668 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q670 := Oom.Laws.V_le _ _ (Oom.eq_le (hi c) _ (@Eq.refl ℕ q326))
                             have q671 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 19) (Int.ofNat 20) rfl
                             let q672 := Oom.V q326
                             have q673 := Oom.fuse_cancel _ _ _ _ _ _ q671 q672 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q674 := Oom.fuse_both _ _ _ _ _ _ q673 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q675 := Oom.Laws.V_mul_l_up _ _ _ (@Eq.refl ℕ q326) _ (@Eq.refl ℕ 20)
                             have q676 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q672 (Oom.dot (Int.ofNat 20) q6 Oom.dotZ))) q675
                             have q677 := Oom.fuse_pos _ _ _ _ _ _ q674 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q676
                             have q678 := Oom.fuse_left _ _ _ _ _ _ q665 q672 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q679 := Oom.fuse_cancel _ _ _ _ _ _ q678 (Oom.V (hi c)) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q680 := Oom.fuse_both _ _ _ _ _ _ q679 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q681 := Oom.fuse_neg _ _ _ _ _ _ q680 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q677
                             have q682 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V (hi c)) (Oom.dot (Int.ofNat 1) q672 Oom.dotZ)))) _ q670 q681
                             have q683 := Oom.fuse_cancel _ _ _ _ _ _ q671 (Oom.V (hi c)) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q685 := Oom.fuse_pos _ _ _ _ _ _ q684 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q682)
                             have q686 := Oom.fuse_left _ _ _ _ _ _ q665 (Oom.V (hi c)) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q687 := Oom.fuse_cancel _ _ _ _ _ _ q686 (Oom.V f.n) (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q688 := Oom.fuse_both _ _ _ _ _ _ q687 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q689 := Oom.fuse_neg _ _ _ _ _ _ q688 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q685
                             have q690 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.V f.n) (Oom.dot (Int.ofNat 1) (Oom.V (hi c)) Oom.dotZ)))) _ (Oom.Laws.V_le _ _
                               (@Format.high c f)) q689
                             have q691 := Oom.fuse_cancel _ _ _ _ _ _ q671 (Oom.V f.n) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q692 := Oom.fuse_both _ _ _ _ _ _ q691 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q693 := Oom.fuse_pos _ _ _ _ _ _ q692 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q690)
                             have q694 := Oom.fuse_left _ _ _ _ _ _ q665 (Oom.V f.n) (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q695 := Oom.fuse_cancel _ _ _ _ _ _ q694 q666 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q696 := Oom.fuse_both _ _ _ _ _ _ q695 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q697 := Oom.fuse_neg _ _ _ _ _ _ q696 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q693
                             have q698 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q666 (Oom.dot (Int.ofNat 1) (Oom.V f.n) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ
                               (2 ^ f.n))) q697
                             have q699 := Oom.fuse_cancel _ _ _ _ _ _ q671 q666 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q700 := Oom.fuse_both _ _ _ _ _ _ q699 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q701 := Oom.fuse_pos _ _ _ _ _ _ q700 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q698)
                             have q702 := Oom.fuse_neg _ _ _ _ _ _ q669 rfl rfl rfl false false q701
                             have q703 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q652 (Oom.dot (Int.ofNat 1) q666 Oom.dotZ)))) _ q664 q702
                             have q704 := Oom.fuse_cancel _ _ _ _ _ _ q671 q652 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q705 := Oom.fuse_both _ _ _ _ _ _ q704 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q706 := Oom.fuse_pos _ _ _ _ _ _ q705 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q703)
                             have q707 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                             let q708 := Oom.L f.progress
                             have q709 := Oom.fuse_left _ _ _ _ _ _ q707 q708 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q710 := Oom.fuse_cancel _ _ _ _ _ _ q709 q651 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q711 := Oom.fuse_both _ _ _ _ _ _ q710 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q712 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.p_eq c))
                             have q713 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                             let q714 := Oom.L (2 ^ c.dp)
                             have q715 := Oom.fuse_cancel _ _ _ _ _ _ q713 q714 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q717 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q714 (Oom.dot (Int.ofNat 1) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                             have q718 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q717
                             have q719 := Oom.fuse_left _ _ _ _ _ _ q707 q714 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q720 := Oom.L c.p
                             have q721 := Oom.fuse_cancel _ _ _ _ _ _ q719 q720 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q723 := Oom.fuse_neg _ _ _ _ _ _ q722 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q718
                             have q724 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q720 (Oom.dot (Int.ofNat 1) q714 Oom.dotZ)))) _ q712 q723
                             have q725 := Oom.fuse_cancel _ _ _ _ _ _ q713 q720 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q726 := Oom.fuse_both _ _ _ _ _ _ q725 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q727 := Oom.fuse_pos _ _ _ _ _ _ q726 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q724)
                             have q728 := Oom.fuse_left _ _ _ _ _ _ q707 q720 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q729 := Oom.fuse_cancel _ _ _ _ _ _ q728 q708 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q730 := Oom.fuse_both _ _ _ _ _ _ q729 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q731 := Oom.fuse_neg _ _ _ _ _ _ q730 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q727
                             have q732 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q708 (Oom.dot (Int.ofNat 1) q720 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.early c f)) q731
                             have q733 := Oom.fuse_cancel _ _ _ _ _ _ q713 q708 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q734 := Oom.fuse_both _ _ _ _ _ _ q733 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q735 := Oom.fuse_pos _ _ _ _ _ _ q734 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q732)
                             have q736 := Oom.fuse_neg _ _ _ _ _ _ q711 rfl rfl rfl false false q735
                             have q737 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q651 (Oom.dot (Int.ofNat 1) q708 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (@Format.slots c f)) q736
                             have q738 := Oom.fuse_pos _ _ _ _ _ _ q663 rfl rfl rfl true _ q706 (Oom.FM.Forward.toHolds _ _ q737)
                             have q739 := Oom.fuse_neg _ _ _ _ _ _ q659 rfl rfl rfl false false q738
                             have q740 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000) (Int.ofNat 1)
                             have q741 := Oom.fuse_right _ _ _ _ _ _ q740 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                             have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 q4 (Int.negSucc 20999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q744 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                             have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q50 (Int.negSucc 20999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q746 := @Eq.refl ℤ (Int.negSucc 21000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             have q747 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q746
                             have q748 := Oom.fuse_pos _ _ _ _ _ _ q747 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q749 := Oom.fuse_pos _ _ _ _ _ _ q743 rfl rfl rfl true _ q748 q143
                             have q750 := Oom.fuse_right _ _ _ _ _ _ q55 q4 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 20999999999999999999999999999999999999) rfl
                             have q751 := Oom.fuse_cancel _ _ _ _ _ _ q750 q6 (Int.negSucc 20) (Int.ofNat 1) rfl
                             have q752 := Oom.fuse_both _ _ _ _ _ _ q751 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q753 := Oom.fuse_pos _ _ _ _ _ _ q752 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q749 q182
                             have q754 := Oom.fuse_cancel _ _ _ _ _ _ q645 q646 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                             have q756 := Oom.fuse_neg _ _ _ _ _ _ q755 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q753
                             have q757 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q655 q739 q756)
                             have q758 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.negSucc 20) (Int.ofNat 21) rfl
                             have q759 := Oom.fuse_cancel _ _ _ _ _ _ q758 q646 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q760 := Oom.fuse_both _ _ _ _ _ _ q759 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q761 := Oom.fuse_pos _ _ _ _ _ _ q760 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q757
                             have q762 := Oom.fuse_neg _ _ _ _ _ _ q649 rfl rfl rfl false false q761
                             have q763 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q637 (Oom.dot (Int.ofNat 1) q646 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _
                               (@Nat.card_prod _ _))) q762
                             have q764 := Oom.fuse_cancel _ _ _ _ _ _ q758 q637 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q765 := Oom.fuse_both _ _ _ _ _ _ q764 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q766 := Oom.fuse_pos _ _ _ _ _ _ q765 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q763)
                             have q768 := fun (q767 : Vec f.n × f.J.ty) => Nat.le_refl q633
                             have q769 := @width_option _ _ (@instFinitePinForall _ _ _ q23 q25)
                             have q770 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (q287 + 1)))
                             have q771 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000001)
                             have q772 := Oom.fuse_cancel _ _ _ _ _ _ q771 q50 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q773 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000000)
                             have q774 := Oom.fuse_both _ _ _ _ _ _ q772 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q773
                             have q775 := Oom.fuse_pos _ _ _ _ _ _ q774 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q776 := Oom.fuse_right _ _ _ _ _ _ q580 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999) rfl
                             have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 q4 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 1))
                             have q779 := Oom.fuse_pos _ _ _ _ _ _ q778 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q775 q143
                             have q780 := Oom.fuse_cancel _ _ _ _ _ _ q581 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q781 := Oom.fuse_both _ _ _ _ _ _ q780 Oom.dotU (Int.negSucc 3) (Int.ofNat 0) (Int.negSucc 1) rfl
                             have q782 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 1) 0 (@Eq.refl Bool true)
                             have q783 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)) q782
                             have q784 := Oom.fuse_pos _ _ _ _ _ _ q781 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q779 q783
                             have q785 := Oom.fuse_left _ _ _ _ _ _ q5 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q786 := Oom.L (q287 + 1)
                             have q787 := Oom.fuse_cancel _ _ _ _ _ _ q785 q786 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q789 := Oom.fuse_neg _ _ _ _ _ _ q788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q784
                             have q790 := Oom.fuse_cancel _ _ _ _ _ _ q555 q786 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q791 := Oom.fuse_both _ _ _ _ _ _ q790 Oom.dotU (Int.ofNat 1) (Int.ofNat 5) (Int.negSucc 3) (@Eq.refl ℤ (Int.negSucc 3))
                             have q792 := Oom.fuse_neg _ _ _ _ _ _ q791 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q554
                             have q793 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q786 q559))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q786 (Oom.dot
                               (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ q770 q792 q789
                             have q794 := Oom.fuse_cancel _ _ _ _ _ _ q14 q786 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q795 := Oom.fuse_both _ _ _ _ _ _ q794 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                             have q796 := Oom.fuse_pos _ _ _ _ _ _ q795 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q793)
                             have q797 := Oom.fuse_left _ _ _ _ _ _ q5 q786 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q798 := Oom.L q633
                             have q799 := Oom.fuse_cancel _ _ _ _ _ _ q797 q798 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q800 := Oom.fuse_both _ _ _ _ _ _ q799 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q801 := Oom.fuse_neg _ _ _ _ _ _ q800 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q796
                             have q802 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q798 (Oom.dot (Int.ofNat 1) q786 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q769)) q801
                             have q803 := Oom.fuse_cancel _ _ _ _ _ _ q14 q798 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                             have q805 := Oom.fuse_pos _ _ _ _ _ _ q804 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q802)
                             have q806 := Oom.fuse_left _ _ _ _ _ _ q5 q798 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q807 := Oom.fuse_cancel _ _ _ _ _ _ q806 q636 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q808 := Oom.fuse_both _ _ _ _ _ _ q807 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q809 := Oom.fuse_neg _ _ _ _ _ _ q808 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q805
                             have q810 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q636 (Oom.dot (Int.ofNat 1) q798 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q768)) q809
                             have q811 := Oom.fuse_left _ _ _ _ _ _ q44 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q812 := Oom.fuse_cancel _ _ _ _ _ _ q811 q636 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q813 := Oom.fuse_both _ _ _ _ _ _ q812 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q814 := Oom.fuse_pos _ _ _ _ _ _ q813 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q766 (Oom.FM.Forward.toHolds _ _ q810)
                             have q815 := Oom.fuse_neg _ _ _ _ _ _ q644 rfl rfl rfl false false q814
                             have q816 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21) (Int.ofNat 2)
                             have q817 := Oom.fuse_both _ _ _ _ _ _ q816 q4 (Int.negSucc 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 10500000000000000000000000000000000000) rfl
                             have q818 := Oom.fuse_cancel _ _ _ _ _ _ q817 q6 (Int.negSucc 20) (Int.ofNat 1) rfl
                             have q819 := Oom.fuse_both _ _ _ _ _ _ q818 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 5))
                             have q820 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10500000000000000000000000000000000001) (Int.ofNat 1)
                             have q821 := Oom.fuse_right _ _ _ _ _ _ q820 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 10500000000000000000000000000000000000999999999999999999999999999999999999999999999999999999) rfl
                             have q822 := Oom.fuse_cancel _ _ _ _ _ _ q821 q4 (Int.negSucc 10500000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 2) (Int.ofNat 0) (Int.negSucc 2) (@Eq.refl ℤ (Int.negSucc 2))
                             have q824 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10500000000000000000000000000000000001000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 10500000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000003)
                             have q825 := Oom.fuse_cancel _ _ _ _ _ _ q824 q50 (Int.negSucc 10500000000000000000000000000000000000999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q826 := @Eq.refl ℤ (Int.negSucc 10500000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000002)
                             have q827 := Oom.fuse_both _ _ _ _ _ _ q825 Oom.dotU (Int.negSucc 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q826
                             have q828 := Oom.fuse_pos _ _ _ _ _ _ q827 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q829 := Oom.fuse_pos _ _ _ _ _ _ q823 rfl rfl rfl true _ q828 q143
                             have q830 := Oom.fuse_pos _ _ _ _ _ _ q819 rfl rfl rfl true _ q829 q182
                             have q831 := Oom.fuse_cancel _ _ _ _ _ _ q7 q635 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q833 := Oom.fuse_neg _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q830
                             have q834 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q640 q815 q833)
                             have q835 := Oom.fuse_cancel _ _ _ _ _ _ q15 q635 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q837 := Oom.fuse_pos _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q834
                             have q838 := Oom.fuse_left _ _ _ _ _ _ q7 q635 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q839 := @Oom.L (@Finset.sum (Vec f.n × f.J.ty) ℕ _ (@univ (Vec f.n × f.J.ty) (Fintype.ofFinite (Vec f.n × f.J.ty))) (fun i => q633))
                             have q840 := Oom.fuse_cancel _ _ _ _ _ _ q838 q839 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q841 := Oom.fuse_both _ _ _ _ _ _ q840 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q842 := Oom.fuse_neg _ _ _ _ _ _ q841 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q837
                             have q843 := @Oom.sum_bound (Vec f.n × f.J.ty) (Fintype.ofFinite (Vec f.n × f.J.ty)) (fun i => q633)
                             have q844 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q839 (Oom.dot (Int.ofNat 1) q635 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q843) q842
                             have q845 := Oom.fuse_cancel _ _ _ _ _ _ q15 q839 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q846 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q847 := Oom.fuse_pos _ _ _ _ _ _ q846 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q844)
                             have q848 := Oom.fuse_left _ _ _ _ _ _ q7 q839 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q849 := Oom.L (tally fun (i : Vec f.n × f.J.ty) => q633)
                             have q850 := Oom.fuse_cancel _ _ _ _ _ _ q848 q849 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q851 := Oom.fuse_both _ _ _ _ _ _ q850 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q852 := Oom.fuse_neg _ _ _ _ _ _ q851 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q847
                             have q853 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q849 (Oom.dot (Int.ofNat (nat_lit 1)) q839 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _
                               (@Oom.eq_le _ _ rfl)) q852
                             have q854 := Oom.fuse_cancel _ _ _ _ _ _ q15 q849 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q855 := Oom.fuse_both _ _ _ _ _ _ q854 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q856 := Oom.fuse_pos _ _ _ _ _ _ q855 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q853)
                             have q857 := Oom.fuse_left _ _ _ _ _ _ q7 q849 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q858 := Oom.L q628
                             have q859 := Oom.fuse_cancel _ _ _ _ _ _ q857 q858 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q860 := Oom.fuse_both _ _ _ _ _ _ q859 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q861 := Oom.fuse_neg _ _ _ _ _ _ q860 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q856
                             have q862 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat (nat_lit 0)) Oom.dotU (Oom.dot (Int.negSucc (nat_lit 0)) q858 (Oom.dot (Int.ofNat (nat_lit 1)) q849 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q628 _
                               (@Oom.eq_le q628 _ (@width_pi _ _ _ q32 (fun (q33 : Vec f.n × f.J.ty) => q34)))) q861
                             have q863 := Oom.fuse_cancel _ _ _ _ _ _ q15 q858 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q864 := Oom.fuse_both _ _ _ _ _ _ q863 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q865 := Oom.fuse_pos _ _ _ _ _ _ q864 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q862)
                             have q866 := Oom.fuse_left _ _ _ _ _ _ q7 q858 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q867 := Oom.L q630
                             have q868 := Oom.fuse_cancel _ _ _ _ _ _ q866 q867 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q869 := Oom.fuse_both _ _ _ _ _ _ q868 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q870 := Oom.fuse_neg _ _ _ _ _ _ q869 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q865
                             have q871 := Oom.fuse_left _ _ _ _ _ _ q290 q6 (Int.negSucc 20) (Int.negSucc 20) rfl
                             have q872 := Oom.fuse_right _ _ _ _ _ _ q871 q45 (Int.ofNat 2) (Int.ofNat 2) rfl
                             let q873 := Oom.L q629
                             have q874 := Oom.fuse_cancel _ _ _ _ _ _ q872 q873 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q875 := Oom.fuse_both _ _ _ _ _ _ q874 Oom.dotU (Int.negSucc 4) (Int.ofNat 7) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                             have q876 := Oom.fuse_right _ _ _ _ _ _ q465 q50 (Int.ofNat 1) (Int.ofNat 2) rfl
                             have q877 := Oom.fuse_left _ _ _ _ _ _ q876 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q878 := Oom.fuse_left _ _ _ _ _ _ q877 q6 (Int.negSucc 20) (Int.negSucc 20) rfl
                             have q879 := Oom.fuse_cancel _ _ _ _ _ _ q878 q45 (Int.ofNat 2) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q880 := Oom.fuse_both _ _ _ _ _ _ q879 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                             have q881 := Oom.fuse_left _ _ _ _ _ _ q55 q50 (Int.ofNat 2) (Int.ofNat 2) rfl
                             have q882 := Oom.fuse_both _ _ _ _ _ _ q881 q4 (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 21000000000000000000000000000000000000) rfl
                             have q883 := Oom.fuse_cancel _ _ _ _ _ _ q882 q6 (Int.negSucc 20) (Int.ofNat 1) rfl
                             have q884 := Oom.fuse_both _ _ _ _ _ _ q883 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                             have q885 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 21000000000000000000000000000000000001) (Int.ofNat 2)
                             have q886 := Oom.fuse_both _ _ _ _ _ _ q885 q50 (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 10500000000000000000000000000000000000499999999999999999999999999999999999999999999999999998) rfl
                             have q887 := Oom.fuse_cancel _ _ _ _ _ _ q886 q4 (Int.negSucc 21000000000000000000000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q888 := Oom.fuse_both _ _ _ _ _ _ q887 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 2))
                             have q889 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10500000000000000000000000000000000000499999999999999999999999999999999999999999999999999999)
                               (Int.ofNat 10500000000000000000000000000000000000499999999999999999999999999999999999999999999999999998999999999999999999)
                             have q890 := Oom.fuse_cancel _ _ _ _ _ _ q889 q50 (Int.negSucc 10500000000000000000000000000000000000499999999999999999999999999999999999999999999999999998) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q891 := @Eq.refl ℤ (Int.negSucc 10500000000000000000000000000000000000499999999999999999999999999999999999999999999999999998999999999999999998)
                             have q892 := Oom.fuse_both _ _ _ _ _ _ q890 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q891
                             have q893 := Oom.fuse_pos _ _ _ _ _ _ q892 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q894 := Oom.fuse_pos _ _ _ _ _ _ q888 rfl rfl rfl true _ q893 q143
                             have q895 := Oom.fuse_pos _ _ _ _ _ _ q884 rfl rfl rfl true _ q894 q182
                             have q896 := Oom.fuse_pos _ _ _ _ _ _ q880 rfl rfl rfl true _ q895 (Oom.FM.Forward.toHolds _ _ q195)
                             have q897 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_pi _ _ _ q18 q37))
                             have q898 := Oom.fuse_right _ _ _ _ _ _ q315 q45 (Int.ofNat 2) (Int.negSucc 1) rfl
                             let q899 := Oom.L (tally fun (i : f.D.ty × Bool) => width (Fin (limit c)))
                             have q900 := Oom.fuse_left _ _ _ _ _ _ q898 q899 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q901 := Oom.fuse_cancel _ _ _ _ _ _ q900 q873 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q902 := Oom.fuse_both _ _ _ _ _ _ q901 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             let q904 := Oom.L (q203 * peak fun (i : f.D.ty × Bool) => width (Fin (limit c)))
                             let q905 := Oom.L (peak fun (i : f.D.ty × Bool) => width (Fin (limit c)))
                             have q908 := fun (q903 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q904 (Oom.dot (Int.ofNat 1) q905 q208)))) (q906 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q904 Oom.dotZ))) => And.left (@Oom.Laws.L_mulRow_up q203 _ _ rfl) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q904 _ _ _ (@Oom.Order.step _ _ q207 q905 _ q208 rfl) rfl) q903) q906
                             have q909 := Oom.fuse_left _ _ _ _ _ _ q898 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q910 := Oom.fuse_left _ _ _ _ _ _ q909 q905 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q911 := Oom.fuse_cancel _ _ _ _ _ _ q910 q904 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q912 := Oom.fuse_both _ _ _ _ _ _ q911 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q913 := Oom.fuse_both _ _ _ _ _ _ q321 q45 (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q207 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q905 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.negSucc 6) (Int.ofNat 6) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                             have q918 := fun (q917 : f.D.ty × Bool) => Nat.le_refl (width (Fin (limit c)))
                             have q919 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin (limit c)))
                             have q920 := Oom.Push.cLog _ _ (Oom.eq_le (limit c) _ (@Eq.refl ℕ (c.p ^ 64)))
                             let q922 := Oom.L (Nat.clog 2 c.p * 64)
                             let q923 := Oom.L (Nat.clog 2 c.p)
                             have q925 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (Nat.clog 2 c.p * 64))
                             have q927 := fun (q921 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q922 (Oom.dot (Int.ofNat 1) (Oom.L 64) (Oom.dot (Int.ofNat 1) q923 Oom.dotZ))))) (q924 : Oom.Miss false (Oom.dot
                               (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q922 Oom.dotZ))) => And.left q925 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q922 _ _ _ (@Oom.Order.step _ _ q923 _ _ _ rfl) rfl) q921) q924
                             have q928 := Oom.fuse_left _ _ _ _ _ _ q316 q923 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q929 := Oom.fuse_left _ _ _ _ _ _ q928 (Oom.L 64) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                             have q930 := Oom.fuse_cancel _ _ _ _ _ _ q929 q922 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q931 := Oom.fuse_both _ _ _ _ _ _ q930 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q932 := Oom.Laws.L_leRow _ _ (Oom.Push.cLog _ _ (Oom.eq_le _ _ (Scale.p_eq c)))
                             have q933 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.C.two c.dp))
                             have q934 := Oom.fuse_left _ _ _ _ _ _ q316 q330 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q935 := Oom.L (Nat.clog 2 (2 ^ c.dp))
                             have q936 := Oom.fuse_cancel _ _ _ _ _ _ q934 q935 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q938 := Oom.fuse_neg _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q392
                             have q939 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q935 (Oom.dot (Int.ofNat 1) q330 Oom.dotZ)))) _ q933 q938
                             have q940 := Oom.fuse_cancel _ _ _ _ _ _ q322 q935 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q941 := Oom.fuse_both _ _ _ _ _ _ q940 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q942 := Oom.fuse_pos _ _ _ _ _ _ q941 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q939)
                             have q943 := Oom.fuse_left _ _ _ _ _ _ q316 q935 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q944 := Oom.fuse_cancel _ _ _ _ _ _ q943 q923 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q945 := Oom.fuse_both _ _ _ _ _ _ q944 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q946 := Oom.fuse_neg _ _ _ _ _ _ q945 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q942
                             have q947 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q923 (Oom.dot (Int.ofNat 1) q935 Oom.dotZ)))) _ q932 q946
                             have q948 := Oom.fuse_cancel _ _ _ _ _ _ q322 q923 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q949 := Oom.fuse_both _ _ _ _ _ _ q948 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q950 := Oom.fuse_pos _ _ _ _ _ _ q949 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q947)
                             have q951 := Oom.fuse_left _ _ _ _ _ _ q406 q923 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q952 := Oom.fuse_cancel _ _ _ _ _ _ q951 (Oom.L 64) (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q953 := Oom.fuse_both _ _ _ _ _ _ q952 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q954 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 64) 6 (@Eq.refl Bool true)
                             have q955 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 64) Oom.dotZ)) q954
                             have q956 := Oom.fuse_pos _ _ _ _ _ _ q953 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q950 q955
                             have q957 := Oom.fuse_neg _ _ _ _ _ _ q931 rfl rfl rfl false false q956
                             have q958 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000033)
                             have q959 := Oom.fuse_cancel _ _ _ _ _ _ q958 q50 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q960 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000032)
                             have q961 := Oom.fuse_both _ _ _ _ _ _ q959 Oom.dotU (Int.negSucc 32) (Int.negSucc 999999999999999999) (Int.negSucc 0) q960
                             have q962 := Oom.fuse_pos _ _ _ _ _ _ q961 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q963 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 65) (Int.ofNat 0) (Int.negSucc 32) rfl
                             have q964 := Oom.fuse_pos _ _ _ _ _ _ q963 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q962 q143
                             have q965 := Oom.fuse_both _ _ _ _ _ _ q375 Oom.dotU (Int.negSucc 6) (Int.negSucc 58) (Int.negSucc 65) rfl
                             have q966 := Oom.fuse_pos _ _ _ _ _ _ q965 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q964 q271
                             have q967 := Oom.fuse_cancel _ _ _ _ _ _ q316 q922 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q968 := Oom.fuse_both _ _ _ _ _ _ q967 Oom.dotU (Int.negSucc 0) (Int.ofNat 6) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q969 := Oom.fuse_neg _ _ _ _ _ _ q968 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q966
                             have q970 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q927 q957 q969)
                             have q971 := Oom.fuse_cancel _ _ _ _ _ _ q322 q922 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q973 := Oom.fuse_pos _ _ _ _ _ _ q972 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q970
                             have q974 := Oom.fuse_left _ _ _ _ _ _ q316 q922 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q975 := Oom.L (Nat.clog 2 (c.p ^ 64))
                             have q976 := Oom.fuse_cancel _ _ _ _ _ _ q974 q975 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q977 := Oom.fuse_both _ _ _ _ _ _ q976 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q978 := Oom.fuse_neg _ _ _ _ _ _ q977 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q973
                             have q979 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q975 (Oom.dot (Int.ofNat 1) q922 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.C.pow c.p 64)) q978
                             have q980 := Oom.fuse_cancel _ _ _ _ _ _ q322 q975 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q981 := Oom.fuse_both _ _ _ _ _ _ q980 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q982 := Oom.fuse_pos _ _ _ _ _ _ q981 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q979)
                             have q983 := Oom.fuse_left _ _ _ _ _ _ q316 q975 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q984 := Oom.L (Nat.clog 2 (limit c))
                             have q985 := Oom.fuse_cancel _ _ _ _ _ _ q983 q984 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q986 := Oom.fuse_both _ _ _ _ _ _ q985 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q987 := Oom.fuse_neg _ _ _ _ _ _ q986 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q982
                             have q988 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q984 (Oom.dot (Int.ofNat 1) q975 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q920) q987
                             have q989 := Oom.fuse_cancel _ _ _ _ _ _ q322 q984 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q990 := Oom.fuse_both _ _ _ _ _ _ q989 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q991 := Oom.fuse_pos _ _ _ _ _ _ q990 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q988)
                             have q992 := Oom.fuse_left _ _ _ _ _ _ q316 q984 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q993 := Oom.L (width (Fin (limit c)))
                             have q994 := Oom.fuse_cancel _ _ _ _ _ _ q992 q993 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q995 := Oom.fuse_both _ _ _ _ _ _ q994 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q996 := Oom.fuse_neg _ _ _ _ _ _ q995 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q991
                             have q997 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q993 (Oom.dot (Int.ofNat 1) q984 Oom.dotZ)))) _ q919 q996
                             have q998 := Oom.fuse_cancel _ _ _ _ _ _ q322 q993 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q999 := Oom.fuse_both _ _ _ _ _ _ q998 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1000 := Oom.fuse_pos _ _ _ _ _ _ q999 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q997)
                             have q1001 := Oom.fuse_left _ _ _ _ _ _ q316 q993 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1002 := Oom.fuse_cancel _ _ _ _ _ _ q1001 q905 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1003 := Oom.fuse_both _ _ _ _ _ _ q1002 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q1004 := Oom.fuse_neg _ _ _ _ _ _ q1003 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1000
                             have q1005 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q905 (Oom.dot (Int.ofNat 1) q993 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (peak_le q918)) q1004
                             have q1006 := Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ q284 (Oom.FM.Forward.toHolds _ _ q1005)
                             have q1007 := Oom.fuse_neg _ _ _ _ _ _ q912 rfl rfl rfl false false q1006
                             have q1008 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000063)
                             have q1009 := Oom.fuse_cancel _ _ _ _ _ _ q1008 q50 (Int.negSucc 499999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1010 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000062)
                             have q1011 := Oom.fuse_both _ _ _ _ _ _ q1009 Oom.dotU (Int.negSucc 62) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1010
                             have q1012 := Oom.fuse_pos _ _ _ _ _ _ q1011 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q1013 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 125) (Int.ofNat 0) (Int.negSucc 62) rfl
                             have q1014 := Oom.fuse_pos _ _ _ _ _ _ q1013 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1012 q143
                             have q1015 := Oom.fuse_left _ _ _ _ _ _ q465 q4 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1016 := Oom.fuse_cancel _ _ _ _ _ _ q1015 q45 (Int.negSucc 1) (Int.ofNat 1) rfl
                             have q1017 := Oom.fuse_both _ _ _ _ _ _ q1016 Oom.dotU (Int.negSucc 7) (Int.negSucc 58) (Int.negSucc 125) rfl
                             have q1018 := Oom.fuse_pos _ _ _ _ _ _ q1017 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1014 q271
                             have q1019 := Oom.fuse_cancel _ _ _ _ _ _ q898 q904 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1020 := Oom.fuse_both _ _ _ _ _ _ q1019 Oom.dotU (Int.negSucc 0) (Int.ofNat 7) (Int.negSucc 7) (@Eq.refl ℤ (Int.negSucc 7))
                             have q1021 := Oom.fuse_neg _ _ _ _ _ _ q1020 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1018
                             have q1022 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q908 q1007 q1021)
                             have q1023 := Oom.fuse_cancel _ _ _ _ _ _ q321 q45 (Int.negSucc 1) (Int.ofNat 2) rfl
                             have q1024 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q904 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1025 := Oom.fuse_both _ _ _ _ _ _ q1024 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1026 := Oom.fuse_pos _ _ _ _ _ _ q1025 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1022
                             have q1027 := Oom.fuse_left _ _ _ _ _ _ q898 q904 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q1028 := @Oom.L (@Finset.sum (f.D.ty × Bool) ℕ _ (@univ (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool))) (fun i => width (Fin (limit c))))
                             have q1029 := Oom.fuse_cancel _ _ _ _ _ _ q1027 q1028 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1030 := Oom.fuse_both _ _ _ _ _ _ q1029 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q1031 := Oom.fuse_neg _ _ _ _ _ _ q1030 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1026
                             have q1032 := @Oom.sum_bound (f.D.ty × Bool) (Fintype.ofFinite (f.D.ty × Bool)) (fun i => width (Fin (limit c)))
                             have q1033 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1028 (Oom.dot (Int.ofNat 1) q904 Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ q1032) q1031
                             have q1034 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q1028 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1035 := Oom.fuse_both _ _ _ _ _ _ q1034 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1036 := Oom.fuse_pos _ _ _ _ _ _ q1035 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1033)
                             have q1037 := Oom.fuse_left _ _ _ _ _ _ q898 q1028 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1038 := Oom.fuse_cancel _ _ _ _ _ _ q1037 q899 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1039 := Oom.fuse_both _ _ _ _ _ _ q1038 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q1040 := Oom.fuse_neg _ _ _ _ _ _ q1039 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1036
                             have q1041 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q899 (Oom.dot (Int.ofNat 1) q1028 Oom.dotZ)))) _ (@Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)) q1040
                             have q1042 := Oom.fuse_cancel _ _ _ _ _ _ q1023 q899 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1043 := Oom.fuse_both _ _ _ _ _ _ q1042 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1044 := Oom.fuse_pos _ _ _ _ _ _ q1043 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1041)
                             have q1045 := Oom.fuse_neg _ _ _ _ _ _ q902 rfl rfl rfl false false q1044
                             have q1046 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q873 (Oom.dot (Int.ofNat 1) q899 Oom.dotZ)))) _ q897 q1045
                             have q1047 := Oom.fuse_pos _ _ _ _ _ _ q875 rfl rfl rfl true _ q896 (Oom.FM.Forward.toHolds _ _ q1046)
                             have q1048 := Oom.fuse_left _ _ _ _ _ _ q7 q873 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1049 := Oom.fuse_cancel _ _ _ _ _ _ q1048 q867 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1050 := Oom.fuse_both _ _ _ _ _ _ q1049 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                             have q1051 := Oom.fuse_neg _ _ _ _ _ _ q1050 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1047
                             have q1052 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q867 (Oom.dot (Int.ofNat 1) q858 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q867 (Oom.dot (Int.ofNat 1) q873 Oom.dotZ)))) _ q631 q870 q1051
                             have q1053 := Oom.fuse_cancel _ _ _ _ _ _ q15 q867 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1054 := Oom.fuse_both _ _ _ _ _ _ q1053 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1055 := Oom.fuse_pos _ _ _ _ _ _ q1054 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1052)
                             have q1056 := Oom.fuse_left _ _ _ _ _ _ q7 q867 (Int.ofNat 1) (Int.ofNat 1) rfl
                             let q1057 := Oom.L q41
                             have q1058 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q1057 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1059 := Oom.fuse_both _ _ _ _ _ _ q1058 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q1060 := Oom.fuse_neg _ _ _ _ _ _ q1059 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1055
                             have q1061 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1057 (Oom.dot (Int.ofNat 1) q867 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q41 _ (@Oom.eq_le q41 _
                               (@width_prod _ _ _ _ q35 (@instFinitePinForall _ _ _ q18 q37)))) q1060
                             have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q15 q1057 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.negSucc 5) (Int.ofNat 6) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1064 := Oom.fuse_pos _ _ _ _ _ _ q1063 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1061)
                             have q1065 := Oom.fuse_left _ _ _ _ _ _ q7 q1057 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1066 := Oom.fuse_cancel _ _ _ _ _ _ q1065 q624 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1067 := Oom.fuse_both _ _ _ _ _ _ q1066 Oom.dotU (Int.ofNat 1) (Int.ofNat 7) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                             have q1068 := Oom.fuse_neg _ _ _ _ _ _ q1067 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1064
                             have q1069 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q624 (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                               (Int.negSucc 0) q624 (Oom.dot (Int.ofNat 1) q1057 Oom.dotZ)))) _ q43 q627 q1068
                             have q1070 := Oom.fuse_cancel _ _ _ _ _ _ q15 q624 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1071 := Oom.fuse_both _ _ _ _ _ _ q1070 Oom.dotU (Int.negSucc 6) (Int.ofNat 7) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1072 := Oom.fuse_pos _ _ _ _ _ _ q1071 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1069)
                             have q1073 := Oom.fuse_left _ _ _ _ _ _ q7 q624 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q8 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 0) (Int.ofNat 7) (Int.negSucc 6) (@Eq.refl ℤ (Int.negSucc 6))
                             have q1076 := Oom.fuse_neg _ _ _ _ _ _ q1075 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1072
                             have q1077 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q8 (Oom.dot (Int.ofNat 1) q624 Oom.dotZ)))) _ q39 q1076
                             have q1078 := Oom.fuse_pos _ _ _ _ _ _ q17 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1077)
                             have q1079 := Oom.fuse_neg _ _ _ _ _ _ q12 rfl rfl rfl false false q1078
                             have q1080 := Oom.fuse_left _ _ _ _ _ _ q13 q4 (Int.ofNat 2) (Int.ofNat 2) rfl
                             have q1081 := Oom.fuse_both _ _ _ _ _ _ q1080 q6 (Int.ofNat 21) (Int.negSucc 499) (Int.negSucc 478) rfl
                             have q1082 := Oom.fuse_cancel _ _ _ _ _ _ q1081 q10 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1083 := Oom.fuse_both _ _ _ _ _ _ q1082 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                             have q1084 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 479) (Int.ofNat 1)
                             have q1085 := Oom.fuse_both _ _ _ _ _ _ q1084 q4 (Int.ofNat 2) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 478999999999999999999999999999999999997) rfl
                             have q1086 := Oom.fuse_cancel _ _ _ _ _ _ q1085 q6 (Int.negSucc 478) (Int.ofNat 1) rfl
                             have q1087 := Oom.fuse_both _ _ _ _ _ _ q1086 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                             have q1088 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 478999999999999999999999999999999999998) (Int.ofNat 1)
                             have q1089 := Oom.fuse_right _ _ _ _ _ _ q1088 q50 (Int.negSucc 999999999999999999999999999999999999999999999999999999)
                               (Int.negSucc 478999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999) rfl
                             have q1090 := Oom.fuse_cancel _ _ _ _ _ _ q1089 q4 (Int.negSucc 478999999999999999999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1091 := Oom.fuse_both _ _ _ _ _ _ q1090 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                             have q1092 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 478999999999999999999999999999999999998000000000000000000000000000000000000000000000000000000)
                               (Int.ofNat 478999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999993)
                             have q1093 := Oom.fuse_cancel _ _ _ _ _ _ q1092 q50 (Int.negSucc 478999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1094 := @Eq.refl ℤ (Int.negSucc 478999999999999999999999999999999999997999999999999999999999999999999999999999999999999999999999999999999999992)
                             have q1095 := Oom.fuse_both _ _ _ _ _ _ q1093 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1094
                             have q1096 := Oom.fuse_pos _ _ _ _ _ _ q1095 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q80
                             have q1097 := Oom.fuse_pos _ _ _ _ _ _ q1091 rfl rfl rfl true _ q1096 q143
                             have q1098 := Oom.fuse_pos _ _ _ _ _ _ q1087 rfl rfl rfl true _ q1097 q182
                             let q1100 := Oom.L (keyspace c)
                             have q1103 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 499) (Int.ofNat 500) rfl
                             have q1104 := Oom.fuse_left _ _ _ _ _ _ q1103 q1100 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q1104 q10 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             let q1108 := Oom.L (c.p ^ shield 500)
                             have q1109 := Oom.eq_le _ (keyspace c) (@Eq.refl ℕ (c.p ^ shield 500))
                             have q1111 := fun (q1107 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1100 (Oom.dot (Int.negSucc 0) q1108 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ q1109 (@Oom.Order.restore _ _ _ _
                               (@Oom.Order.step _ _ q1108 q1100 _ _ rfl) q1107)
                             have q1112 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 500)) _ (shield_eq 500) (@Eq.refl Bool true)
                             have q1113 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500)
                             have q1114 := Oom.fuse_right _ _ _ _ _ _ q1113 q6 (Int.negSucc 499) (Int.ofNat 1) rfl
                             have q1115 := Oom.fuse_left _ _ _ _ _ _ q1114 q720 (Int.negSucc 499) (Int.negSucc 0) rfl
                             have q1116 := Oom.fuse_cancel _ _ _ _ _ _ q1115 q1108 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1117 := Oom.fuse_both _ _ _ _ _ _ q1116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1120 := fun (q1118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q720 (Oom.dot (Int.negSucc 0) q714 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                               (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q714 q720 _ _ rfl) q1118)
                             have q1121 := Oom.fuse_right _ _ _ _ _ _ q3 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1122 := Oom.fuse_left _ _ _ _ _ _ q1121 q714 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1123 := Oom.fuse_cancel _ _ _ _ _ _ q1122 q720 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1124 := Oom.fuse_both _ _ _ _ _ _ q1123 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1125 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                             have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q714 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1128 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q714 (Oom.dot (Int.negSucc 0) q6 Oom.dotZ))) (Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp)))
                             have q1129 := Oom.fuse_pos _ _ _ _ _ _ q1127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1128
                             have q1130 := Oom.fuse_neg _ _ _ _ _ _ q1124 rfl rfl rfl false false q1129
                             have q1131 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1120 q1130)
                             have q1132 := Oom.fuse_cancel _ _ _ _ _ _ q1125 q720 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1133 := Oom.fuse_both _ _ _ _ _ _ q1132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1134 := Oom.fuse_pos _ _ _ _ _ _ q1133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1131
                             have q1135 := Oom.fuse_neg _ _ _ _ _ _ q1117 rfl rfl rfl false false q1134
                             have q1136 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1108 (Oom.dot (Int.negSucc 499) q720 Oom.dotZ)))) _ q1112 q1135
                             have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q13 q6 (Int.ofNat 500) (Int.negSucc 499) rfl
                             have q1138 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q1108 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1139 := Oom.fuse_both _ _ _ _ _ _ q1138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1140 := Oom.fuse_pos _ _ _ _ _ _ q1139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1136)
                             have q1141 := Oom.fuse_left _ _ _ _ _ _ q1103 q1108 (Int.negSucc 0) (Int.negSucc 0) rfl
                             have q1142 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q1100 (Int.ofNat 1) (Int.ofNat 1) rfl
                             have q1143 := Oom.fuse_both _ _ _ _ _ _ q1142 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                             have q1144 := Oom.fuse_neg _ _ _ _ _ _ q1143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1140
                             have q1145 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1111 q1144)
                             have q1146 := Oom.fuse_cancel _ _ _ _ _ _ q1137 q1100 (Int.negSucc 0) (Int.ofNat 1) rfl
                             have q1147 := Oom.fuse_both _ _ _ _ _ _ q1146 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                             have q1148 := Oom.fuse_pos _ _ _ _ _ _ q1147 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1145
                             have q1149 := Oom.fuse_neg _ _ _ _ _ _ q1106 rfl rfl rfl true true q1148
                             have q1153 := fun (q1 : Nat.lt (keyspace c) q2) => have q1102 := (fun (q1099 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q10 (Oom.dot (Int.negSucc 0) q1100 Oom.dotZ)))) => And.left
                               (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1100 q10 _ _ rfl) q1099) :); have q1150 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1102 q1149) :);
                               have q1151 := (Oom.fuse_pos _ _ _ _ _ _ q1083 rfl rfl rfl false _ q1098 q1150 :);
                               (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q10 (Oom.dot (Int.ofNat 1) q8 Oom.dotZ)))) _ (@Oom.Laws.L_leRow q2 _ (@Oom.eq_le q2 _
                                  (@Panel.bus_width c f))) q1079 q1151 :)
                             exact Nat.le_of_not_gt q1153))) no

lemma Point.result {k : Index f} (x : k.Point) {key d} (h : k.Works key d)
    (ext : c.Exterior) (u : c.Scratch) (see : x.files = k.stage.view u) :
    verdict d ext u (k.job key x.front) = x.product ext (x.payload.get u) := by
  rw [product, Fintype.prod_prod_type]
  exact prod_congr rfl fun _ _ => x.sign key ext u see _ d (h _ _)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Index

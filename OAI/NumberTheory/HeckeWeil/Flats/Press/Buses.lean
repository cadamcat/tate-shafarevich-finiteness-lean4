-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Block
public import OAI.NumberTheory.HeckeWeil.Flats.Press.Stencil
public import OAI.NumberTheory.HeckeWeil.Flats.Sort

/-! Circuit library instances for the planner types. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Finset

namespace OAI.NumberTheory.HeckeWeil.Flats.Press

namespace Circuit

-- choose the canonical Fin representation
scoped instance : Bus (ZMod 2) := inferInstanceAs (Bus (Fin 2))

scoped instance : Finite (Pin (ZMod 2)) := inferInstanceAs (Finite (Pin (Fin 2)))

lemma width_bit : width (ZMod 2) = 1 := by
  change width (Fin 2) = 1
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin 2))
   have q3 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
   have q4 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L (width (Fin 2))) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q7 := Oom.C.num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true) (@Eq.refl Bool true)
   have q8 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q9 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q10 := Oom.fuse_both _ _ _ _ _ _ q9 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q11 := Oom.fuse_pos _ _ _ _ _ _ q10 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 1 rfl 0 (@Eq.refl Bool true)))
   have q12 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q14 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q15 := Oom.fuse_neg _ _ _ _ _ _ q14 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q11
   have q16 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ q7)) q15
   have q17 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q18 := Oom.fuse_both _ _ _ _ _ _ q17 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q19 := Oom.fuse_pos _ _ _ _ _ _ q18 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q16)
   have q20 := Oom.fuse_neg _ _ _ _ _ _ q6 rfl rfl rfl false false q19
   have q24 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L 1) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (width (Fin 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q26 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q27 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L 1) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q28 := Oom.fuse_both _ _ _ _ _ _ q27 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q29 := Oom.fuse_pos _ _ _ _ _ _ q28 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_lo _ 1 rfl 0 (@Eq.refl Bool true)))
   have q30 := Oom.fuse_neg _ _ _ _ _ _ q26 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true true q29
   have q32 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (width (Fin 2))) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q33 := Oom.fuse_both _ _ _ _ _ _ q32 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q36 := fun (q1 : Nat.lt 1 (width (Fin 2))) => have q23 := (fun (q21 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin 2))) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => And.left
     (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q21) :); have q31 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q30) :); have q34 := (Oom.fuse_pos _ _ _ _ _ _ q33
     (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ Oom.miss_zero q31 :);
     (Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin 2))) (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) _ q2 q20 q34 :)
   have q40 := fun (q38 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (width (Fin 2))) (Oom.dot (Int.negSucc 0) (Oom.L (Nat.clog 2 2)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
     (@width_fin 2))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q38)
   have q43 := fun (q41 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (Nat.clog 2 2)) (Oom.dot (Int.negSucc 0) (Oom.L 1) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ q7))
     (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q41)
   have q44 := Oom.fuse_cancel _ _ _ _ _ _ q24 (Oom.L (Nat.clog 2 2)) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q45 := Oom.fuse_both _ _ _ _ _ _ q44 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q46 := Oom.fuse_neg _ _ _ _ _ _ q45 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q29
   have q47 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q43 q46)
   have q48 := Oom.fuse_cancel _ _ _ _ _ _ q8 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q49 := Oom.fuse_both _ _ _ _ _ _ q48 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
   have q50 := Oom.fuse_pos _ _ _ _ _ _ q49 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q47
   have q51 := Oom.fuse_left _ _ _ _ _ _ q3 (Oom.L (Nat.clog 2 2)) (Int.negSucc 0) (Int.negSucc 0) rfl
   have q52 := Oom.fuse_cancel _ _ _ _ _ _ q51 (Oom.L (width (Fin 2))) (Int.ofNat 1) (Int.ofNat 1) rfl
   have q53 := Oom.fuse_both _ _ _ _ _ _ q52 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q50
   have q55 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q40 q54)
   have q56 := Oom.fuse_pos _ _ _ _ _ _ q33 rfl rfl rfl true _ Oom.miss_zero q55
   have q58 := fun (q37 : Nat.lt (width (Fin 2)) 1) => Oom.FM.Forward.lift1 (Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (width (Fin 2))) (Oom.dot (Int.ofNat 1) (Oom.L 1) Oom.dotZ)))) _ (And.left
     (Oom.Laws.L_ltRow _ _ q37)) (@Oom.fuse_neg _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q12 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true)
     (@Eq.refl Bool true) _ _ q11) q56
   exact Nat.le_antisymm (Nat.le_of_not_gt q36) (Nat.le_of_not_gt q58))

variable (a : Alphabet)

/-- Bus when working with abstract alphabets as data (site, direction etc.). Not intended to
coincide with other buses that may exist on a concrete realization type. In particular
be careful about using gate bounds across alphabet instantiation; e.g. the socket
alphabet which is changed to an explicit product at a layer transition is used for
indexing, not encoded here. -/
instance : Bus a.ty := .equiv (Finite.equivFin a.ty)

instance : Finite (Pin a.ty) := inferInstanceAs (Finite (Pin (Fin (Nat.card a.ty))))

lemma width_alpha : width a.ty = Nat.clog 2 (Nat.card a.ty) := by
  change width (Fin (Nat.card a.ty)) = _
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Nat.clog 2 (Nat.card a.ty)
   let q3 := width (Fin (Nat.card a.ty))
   have q4 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
   have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L q2) (Int.ofNat 1) (Int.negSucc 0) rfl
   have q6 := Oom.fuse_cancel _ _ _ _ _ _ q5 (Oom.L q3) (Int.negSucc 0) (Int.ofNat 1) rfl
   have q7 := Oom.fuse_both _ _ _ _ _ _ q6 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
   let q9 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q3) (Oom.dot (Int.negSucc 0) (Oom.L q2) Oom.dotZ))
   have q14 := fun (q1 : Nat.lt q2 q3) => have q11 := (fun (q8 : Oom.Miss true q9) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q8) :);
     have q12 := (Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl false _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q11) :); (Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (@width_fin (Nat.card a.ty))) q12 :)
   have q17 := Oom.eq_le _ _ (Oom.eq_bwd _ _ (@width_fin (Nat.card a.ty)))
   have q19 := fun (q16 : Oom.Miss false q9) => Oom.Laws.L_leRow _ _ q17 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q16)
   have q20 := Oom.fuse_pos _ _ _ _ _ _ q7 rfl rfl rfl true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q19)
   have q21 := fun (q15 : Nat.lt q3 q2) => And.left (Oom.Laws.L_ltRow _ _ q15) q20
   exact Nat.le_antisymm (Nat.le_of_not_gt q14) (Nat.le_of_not_gt q21))

variable (g : Shape) (k : ℕ) (D D' B X H : Type)
  [Finite D] [Finite D'] [Bus D'] [Finite (Pin D')]
  [Finite B] [Bus B] [Finite (Pin B)]
  [Finite X] [Bus X] [Finite (Pin X)]
  [Bus H] [Finite (Pin H)]

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus : Bus (Frame D B X) := Bus.equiv
  (Equiv.mk (fun p : Frame D B X => p.dart) (fun t : B → Port D → B × X => (⟨t⟩ : Frame D B X)) (fun _ => rfl) (fun _ => rfl))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus_width :
    width (Frame D B X) = width (B → Port D → B × X) := rfl

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus_mk :
    Gates (fun t : B → Port D → B × X => (⟨t⟩ : Frame D B X)) 0 := Cost.own (B → Port D → B × X)

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus_proj_dart :
    Gates (fun p : Frame D B X => p.dart) 0 :=
  let h : Cost (.own (Frame D B X)) (fun p : Frame D B X => p.dart) 0 := Cost.own (Frame D B X)
  h

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus_pin : Finite (Pin (Frame D B X)) :=
  inferInstanceAs (Finite (Pin (B → Port D → B × X)))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Frame.bus_finite : Finite (Frame D B X) := Bus.finite (Frame D B X)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus : Bus (Layout g k D) := Bus.equiv
  (Equiv.mk (fun p : Layout g k D => (p.active, (p.body, p.exit))) (fun t : (Vec k → Bool) × (Vec k → g.S.ty) × (Vec k → Port D → g.S.ty) => (⟨t.1, t.2.1, t.2.2⟩ : Layout g k D)) (fun _ => rfl) (fun _ => rfl))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_width :
    width (Layout g k D) = width ((Vec k → Bool) × (Vec k → g.S.ty) × (Vec k → Port D → g.S.ty)) := rfl

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_mk :
    Gates (fun t : (Vec k → Bool) × (Vec k → g.S.ty) × (Vec k → Port D → g.S.ty) => (⟨t.1, t.2.1, t.2.2⟩ : Layout g k D)) 0 := Cost.own ((Vec k → Bool) × (Vec k → g.S.ty) × (Vec k → Port D → g.S.ty))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_proj_active :
    Gates (fun p : Layout g k D => p.active) 0 :=
  let h : Cost (.own (Layout g k D)) (fun p : Layout g k D => (p.active, (p.body, p.exit))) 0 := Cost.own (Layout g k D)
  (Cost.fst h)

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_proj_body :
    Gates (fun p : Layout g k D => p.body) 0 :=
  let h : Cost (.own (Layout g k D)) (fun p : Layout g k D => (p.active, (p.body, p.exit))) 0 := Cost.own (Layout g k D)
  (Cost.fst (Cost.snd h))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_proj_exit :
    Gates (fun p : Layout g k D => p.exit) 0 :=
  let h : Cost (.own (Layout g k D)) (fun p : Layout g k D => (p.active, (p.body, p.exit))) 0 := Cost.own (Layout g k D)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_pin : Finite (Pin (Layout g k D)) :=
  inferInstanceAs (Finite (Pin ((Vec k → Bool) × (Vec k → g.S.ty) × (Vec k → Port D → g.S.ty))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Layout.bus_finite : Finite (Layout g k D) := Bus.finite (Layout g k D)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus : Bus (Routes g k D D') := Bus.equiv
  (Equiv.mk (fun p : Routes g k D D' => (p.old, p.supply)) (fun t : (Vec k → Port D → Trace g D') × (g.A.ty → Trace g D') => (⟨t.1, t.2⟩ : Routes g k D D')) (fun _ => rfl) (fun _ => rfl))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_width :
    width (Routes g k D D') = width ((Vec k → Port D → Trace g D') × (g.A.ty → Trace g D')) := rfl

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_mk :
    Gates (fun t : (Vec k → Port D → Trace g D') × (g.A.ty → Trace g D') => (⟨t.1, t.2⟩ : Routes g k D D')) 0 := Cost.own ((Vec k → Port D → Trace g D') × (g.A.ty → Trace g D'))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_proj_old :
    Gates (fun p : Routes g k D D' => p.old) 0 :=
  let h : Cost (.own (Routes g k D D')) (fun p : Routes g k D D' => (p.old, p.supply)) 0 := Cost.own (Routes g k D D')
  (Cost.fst h)

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_proj_supply :
    Gates (fun p : Routes g k D D' => p.supply) 0 :=
  let h : Cost (.own (Routes g k D D')) (fun p : Routes g k D D' => (p.old, p.supply)) 0 := Cost.own (Routes g k D D')
  (Cost.snd h)

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_pin : Finite (Pin (Routes g k D D')) :=
  inferInstanceAs (Finite (Pin ((Vec k → Port D → Trace g D') × (g.A.ty → Trace g D'))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Routes.bus_finite : Finite (Routes g k D D') := Bus.finite (Routes g k D D')

set_option synthInstance.maxSize 512 in -- `Finite` for pins
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus : Bus (Local g k D D' H) := Bus.equiv
  (Equiv.mk (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes))))
     (fun t : ((g.R.ty → Layout g k D) × (Vec k → g.R.ty)) × (Bool → g.L.ty → Port D' → H × g.L.ty) × (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty) × (Bool → g.R.ty → Routes g k D D') =>
     (⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩ : Local g k D D' H)) (fun _ => rfl) (fun _ => rfl))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_width :
    width (Local g k D D' H) = width (((g.R.ty → Layout g k D) × (Vec k → g.R.ty)) × (Bool → g.L.ty → Port D' → H × g.L.ty) × (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty) × (Bool → g.R.ty → Routes g k D D')) := rfl

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_mk :
    Gates (fun t : ((g.R.ty → Layout g k D) × (Vec k → g.R.ty)) × (Bool → g.L.ty → Port D' → H × g.L.ty) × (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty) × (Bool → g.R.ty → Routes g k D D') =>
      (⟨t.1.1, t.1.2, t.2.1, t.2.2.1, t.2.2.2⟩ : Local g k D D' H)) 0 := Cost.own
      (((g.R.ty → Layout g k D) × (Vec k → g.R.ty)) × (Bool → g.L.ty → Port D' → H × g.L.ty) × (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty) × (Bool → g.R.ty → Routes g k D D'))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_proj_layout :
    Gates (fun p : Local g k D D' H => p.layout) 0 :=
  let h : Cost (.own (Local g k D D' H)) (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes)))) 0 := Cost.own (Local g k D D' H)
  (Cost.fst (Cost.fst h))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_proj_owner :
    Gates (fun p : Local g k D D' H => p.owner) 0 :=
  let h : Cost (.own (Local g k D D' H)) (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes)))) 0 := Cost.own (Local g k D D' H)
  (Cost.snd (Cost.fst h))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_proj_dart :
    Gates (fun p : Local g k D D' H => p.dart) 0 :=
  let h : Cost (.own (Local g k D D' H)) (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes)))) 0 := Cost.own (Local g k D D' H)
  (Cost.fst (Cost.snd h))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_proj_pull :
    Gates (fun p : Local g k D D' H => p.pull) 0 :=
  let h : Cost (.own (Local g k D D' H)) (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes)))) 0 := Cost.own (Local g k D D' H)
  (Cost.fst (Cost.snd (Cost.snd h)))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_proj_routes :
    Gates (fun p : Local g k D D' H => p.routes) 0 :=
  let h : Cost (.own (Local g k D D' H)) (fun p : Local g k D D' H => ((p.layout, p.owner), (p.dart, (p.pull, p.routes)))) 0 := Cost.own (Local g k D D' H)
  (Cost.snd (Cost.snd (Cost.snd h)))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_pin : Finite (Pin (Local g k D D' H)) :=
  inferInstanceAs (Finite (Pin (((g.R.ty → Layout g k D) × (Vec k → g.R.ty)) × (Bool → g.L.ty → Port D' → H × g.L.ty) × (Bool → g.L.ty → g.C.ty → H × g.R.ty × g.S.ty) × (Bool → g.R.ty → Routes g k D D'))))

set_option synthInstance.maxSize 512 in -- `Finite` for pins
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Local.bus_finite : Finite (Local g k D D' H) := Bus.finite (Local g k D D' H)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus : Bus (Plan g k D D' B X) := Bus.equiv
  (Equiv.mk (fun p : Plan g k D D' B X => (p.graph, (p.pull, p.routes))) (fun t : Frame D' (CellBase g B) X × (CellBase g B → g.C.ty → BoxBase g B × X × g.S.ty) × (BoxBase g B → Routes g k D D') => (⟨t.1, t.2.1, t.2.2⟩ : Plan g k D D' B X))
     (fun _ => rfl) (fun _ => rfl))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_width :
    width (Plan g k D D' B X) = width (Frame D' (CellBase g B) X × (CellBase g B → g.C.ty → BoxBase g B × X × g.S.ty) × (BoxBase g B → Routes g k D D')) := rfl

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_mk :
    Gates (fun t : Frame D' (CellBase g B) X × (CellBase g B → g.C.ty → BoxBase g B × X × g.S.ty) × (BoxBase g B → Routes g k D D') => (⟨t.1, t.2.1, t.2.2⟩ : Plan g k D D' B X)) 0 := Cost.own (Frame D'
      (CellBase g B) X × (CellBase g B → g.C.ty → BoxBase g B × X × g.S.ty) × (BoxBase g B → Routes g k D D'))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_proj_graph :
    Gates (fun p : Plan g k D D' B X => p.graph) 0 :=
  let h : Cost (.own (Plan g k D D' B X)) (fun p : Plan g k D D' B X => (p.graph, (p.pull, p.routes))) 0 := Cost.own (Plan g k D D' B X)
  (Cost.fst h)

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_proj_pull :
    Gates (fun p : Plan g k D D' B X => p.pull) 0 :=
  let h : Cost (.own (Plan g k D D' B X)) (fun p : Plan g k D D' B X => (p.graph, (p.pull, p.routes))) 0 := Cost.own (Plan g k D D' B X)
  (Cost.fst (Cost.snd h))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_proj_routes :
    Gates (fun p : Plan g k D D' B X => p.routes) 0 :=
  let h : Cost (.own (Plan g k D D' B X)) (fun p : Plan g k D D' B X => (p.graph, (p.pull, p.routes))) 0 := Cost.own (Plan g k D D' B X)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_pin : Finite (Pin (Plan g k D D' B X)) :=
  inferInstanceAs (Finite (Pin (Frame D' (CellBase g B) X × (CellBase g B → g.C.ty → BoxBase g B × X × g.S.ty) × (BoxBase g B → Routes g k D D'))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Plan.bus_finite : Finite (Plan g k D D' B X) := Bus.finite (Plan g k D D' B X)
instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus : Bus (Pattern g k D D' B X) := Bus.equiv
  (Equiv.mk (fun p : Pattern g k D D' B X => (p.layout, (p.owner, p.plan))) (fun t : (BoxBase g B → Layout g k D) × (B → Vec k → g.R.ty) × (Bool → Press.Plan g k D D' B X) => (⟨t.1, t.2.1, t.2.2⟩ : Pattern g k D D' B X)) (fun _ => rfl)
     (fun _ => rfl))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_width :
    width (Pattern g k D D' B X) = width ((BoxBase g B → Layout g k D) × (B → Vec k → g.R.ty) × (Bool → Press.Plan g k D D' B X)) := rfl

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_mk :
    Gates (fun t : (BoxBase g B → Layout g k D) × (B → Vec k → g.R.ty) × (Bool → Press.Plan g k D D' B X) => (⟨t.1, t.2.1, t.2.2⟩ : Pattern g k D D' B X)) 0 := Cost.own
      ((BoxBase g B → Layout g k D) × (B → Vec k → g.R.ty) × (Bool → Press.Plan g k D D' B X))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_proj_layout :
    Gates (fun p : Pattern g k D D' B X => p.layout) 0 :=
  let h : Cost (.own (Pattern g k D D' B X)) (fun p : Pattern g k D D' B X => (p.layout, (p.owner, p.plan))) 0 := Cost.own (Pattern g k D D' B X)
  (Cost.fst h)

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_proj_owner :
    Gates (fun p : Pattern g k D D' B X => p.owner) 0 :=
  let h : Cost (.own (Pattern g k D D' B X)) (fun p : Pattern g k D D' B X => (p.layout, (p.owner, p.plan))) 0 := Cost.own (Pattern g k D D' B X)
  (Cost.fst (Cost.snd h))

omit [Finite D] [Finite D'] [Finite (Pin D')] [Finite B] [Finite (Pin B)] [Finite X] [Finite (Pin X)] [Finite (Pin H)] in
lemma _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_proj_plan :
    Gates (fun p : Pattern g k D D' B X => p.plan) 0 :=
  let h : Cost (.own (Pattern g k D D' B X)) (fun p : Pattern g k D D' B X => (p.layout, (p.owner, p.plan))) 0 := Cost.own (Pattern g k D D' B X)
  (Cost.snd (Cost.snd h))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_pin : Finite (Pin (Pattern g k D D' B X)) :=
  inferInstanceAs (Finite (Pin ((BoxBase g B → Layout g k D) × (B → Vec k → g.R.ty) × (Bool → Press.Plan g k D D' B X))))

instance _root_.OAI.NumberTheory.HeckeWeil.Flats.Press.Pattern.bus_finite : Finite (Pattern g k D D' B X) := Bus.finite (Pattern g k D D' B X)

end OAI.NumberTheory.HeckeWeil.Flats.Press.Circuit

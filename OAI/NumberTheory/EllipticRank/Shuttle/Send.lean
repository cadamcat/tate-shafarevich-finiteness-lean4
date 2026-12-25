-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Shuttle.Cable
public import OAI.NumberTheory.EllipticRank.HX.Spell
public import OAI.NumberTheory.EllipticRank.HX.Matrix

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open OAI.NumberTheory.RankCircuits NSA Growth HX
set_option synthInstance.maxSize 4096

attribute [local implicit_reducible] Knobs.prod Knobs.pi
variable {z : Input} {r : Zoom z} {m : Mill z} {M : Mill r.high}

/-- A cable preserving numerator and denominator. -/
structure Shuttle (c : Chute r m M) (X : M.C.Obj) (x : m.C.Obj)
    extends Cable c X.wire x.wire where
  num : toCable.zip X.num = x.num
  den : toCable.zip X.den = x.den

namespace Shuttle
variable {c : Chute r m M}
variable {X Y Z T : M.C.Obj} {x y v t : m.C.Obj}
variable {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]
variable (p : Shuttle c X x) (q : Shuttle c Y y) (k : Shuttle c Z v)

/-- Transfer cuts by zip. -/
def send (U : X.Sub) : x.Sub where
  zone := p.zip U.zone
  lo := p.den ▸ p.mono U.lo
  hi := p.num ▸ p.mono U.hi

theorem legal_send : Legal p.send := by unfold send; exact fun I => plot_fun (α := fun i => Obj.Sub X) (β := fun i x_1 => Obj.Sub x) fun J r_1 x_1 a => Plot.app (α := fun i => Cable.zip p.toCable (x_1 i).zone ≤ x.num) (β := fun i x_2 =>
                                          Obj.Sub x) (f := fun i => Obj.Sub.mk (Cable.zip p.toCable (x_1 i).zone)
                                          ((fun {z : Input} {r : Zoom z} {m : Mill z} {M : Mill (Zoom.high r)} {c : Chute r m M} {X : HX.Obj M.C} {x : HX.Obj m.C} (p : Shuttle c X x) (U : Obj.Sub X) => (Eq.rec (motive := fun x_2 h =>
                                          x_2 ≤ Cable.zip p.toCable U.zone) (Cable.mono p.toCable U.lo) p.den : x.den ≤ Cable.zip p.toCable U.zone)) p (x_1 i))) (Plot.app (α := fun i => x.den ≤ Cable.zip p.toCable (x_1 i).zone)
                                          (β := fun i x_2 => Cable.zip p.toCable (x_1 i).zone ≤ x.num → Obj.Sub x) (Plot.app (α := fun i => m.C.Zone x.wire) (β := fun i x_2 => x.den ≤ x_2 → x_2 ≤ x.num → Obj.Sub x) (Plot.app (α := fun i =>
                                          HX.Obj m.C) (β := fun i x => (zone : m.C.Zone x.wire) → x.den ≤ zone → zone ≤ x.num → Obj.Sub x) (Obj.Sub.legal_mk J) (legal_auto x J)) (x := fun i => Cable.zip p.toCable (x_1 i).zone) (Plot.app
                                          (α := fun i => M.C.Zone X.wire) (β := fun i x_2 => m.C.Zone x.wire) (Cable.legal_zip p.toCable J) (x := fun i => (x_1 i).zone) (Plot.app (α := fun i => Obj.Sub X) (β := fun i x => M.C.Zone X.wire)
                                          (Plot.app (α := fun i => HX.Obj M.C) (β := fun i x => Obj.Sub x → M.C.Zone x.wire) (Obj.Sub.legal_zone J) (legal_auto X J)) (x := fun i => x_1 i) ‹Plot (α := fun i => Obj.Sub X)
                                          (S := M.C.zoneSpace) x_1›))) (x := fun i => (fun {z : Input} {r : Zoom z} {m : Mill z} {M : Mill (Zoom.high r)} {c : Chute r m M} {X : HX.Obj M.C} {x : HX.Obj m.C} (p : Shuttle c X x)
                                          (U : Obj.Sub X) => (Eq.rec (motive := fun x_2 h => x_2 ≤ Cable.zip p.toCable U.zone) (Cable.mono p.toCable U.lo) p.den : x.den ≤ Cable.zip p.toCable U.zone)) p (x_1 i)) (plot_proof (p := fun i =>
                                          x.den ≤ Cable.zip p.toCable (x_1 i).zone) fun i => (fun {z : Input} {r : Zoom z} {m : Mill z} {M : Mill (Zoom.high r)} {c : Chute r m M} {X : HX.Obj M.C} {x : HX.Obj m.C} (p : Shuttle c X x)
                                          (U : Obj.Sub X) => (Eq.rec (motive := fun x_2 h => x_2 ≤ Cable.zip p.toCable U.zone) (Cable.mono p.toCable U.lo) p.den : x.den ≤ Cable.zip p.toCable U.zone)) p (x_1 i))) (x := fun i =>
                                          (fun {z : Input} {r : Zoom z} {m : Mill z} {M : Mill (Zoom.high r)} {c : Chute r m M} {X : HX.Obj M.C} {x : HX.Obj m.C} (p : Shuttle c X x) (U : Obj.Sub X) => (Eq.rec (motive := fun x_2 h =>
                                          Cable.zip p.toCable U.zone ≤ x_2) (Cable.mono p.toCable U.hi) p.num : Cable.zip p.toCable U.zone ≤ x.num)) p (x_1 i)) (plot_proof (p := fun i => Cable.zip p.toCable (x_1 i).zone ≤ x.num) fun i =>
  (fun {z : Input} {r : Zoom z} {m : Mill z} {M : Mill (Zoom.high r)} {c : Chute r m M} {X : HX.Obj M.C} {x : HX.Obj m.C} (p : Shuttle c X x) (U : Obj.Sub X) => (Eq.rec (motive := fun x_2 h => Cable.zip p.toCable U.zone ≤ x_2)
  (Cable.mono p.toCable U.hi) p.num : Cable.zip p.toCable U.zone ≤ x.num)) p (x_1 i))

theorem zone (U : X.Sub) : (p.send U).zone = p.zip U.zone := rfl

@[simp] theorem send_top : p.send ⊤ = ⊤ := Obj.Sub.zone_injective p.num
@[simp] theorem send_bot : p.send ⊥ = ⊥ := Obj.Sub.zone_injective p.den

@[simp] theorem send_inf (U V : X.Sub) :
    p.send (U ⊓ V) = p.send U ⊓ p.send V :=
  Obj.Sub.zone_injective (p.zip_inf _ _)

@[simp] theorem send_sup (U V : X.Sub) :
    p.send (U ⊔ V) = p.send U ⊔ p.send V :=
  Obj.Sub.zone_injective (p.zip_sup _ _)

theorem send_mono : Monotone p.send := fun _ _ h =>
  Obj.Sub.zone_le.mp (p.mono (Obj.Sub.zone_le.mpr h))

theorem ht_send (U : X.Sub) :
    (M.ht U.zone).val =ₐ[z.G.v] (m.ht (p.send U).zone).val :=
  p.ht_zip U.zone

theorem dim_send (U : X.Sub) :
    U.dim.val =ₐ[z.G.v] (p.send U).dim.val := by
  unfold Obj.Sub.dim; rw [zone,←p.den]
  rw [Scale.R.val_sub,Scale.R.val_sub]
  change _ - _ ≺ₐ[z.G.v] 1
  rw [sub_sub_sub_comm]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Input.instLightGMarks (Zoom.high r)
   have q3 := Input.instLightGMarks z
   let q4 := Scale.R.val (Zone.dim U.zone) - Scale.R.val (Zone.dim (Cable.zip p.toCable U.zone))
   let q5 := Scale.R.val (Zone.dim X.den) - Scale.R.val (Zone.dim (Cable.zip p.toCable X.den))
   let q6 := q4 - q5
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.two q9
   let q11 := Tropic.Step.one q9
   let q12 : (Tropic.Basis q9) := { base := 7, env := Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q5) fun h => q11) (Tropic.fork q9 2 (fun h => q6) fun h => q4) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q12 2 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 3 q4 7 rfl rfl) (Tropic.Op.subRow q9 q4 q5)
   have q14 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q18 := @Cable.dim_zip z r m M c X.wire x.wire p.toCable X.den
   have q19 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v z.G) q11 q5) (@Iff.refl _) q18
   have q31 := Tropic.checked q9 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2)))))) 7 rfl rfl
   have q33 := fun (q1 : ¬Much (Scale.v z.G) q6 1) => have q17 := (fun (q16 : ¬Tropic.Cmp q9 (Scale.v z.G) q11 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q16) :); have q20 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q17)
     (Tropic.Step.cmp_z _ _ _ _ q19) :); have q22 := (fun (q15 : Tropic.Cmp q9 q10 q6 q4) => have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q12 3 q4 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 1 q11 7 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) (@Cable.dim_zip z r m M c _ _ _ _)) (Tropic.Step.cmp_link _ _ _ _ q15 q20) _ (@Tropic.Mag.plus q9 q12 _ _ (@Tropic.Mag.weak q9 q12 _ _ q11 _ (Tropic.spot_intro q9 q12 1 q11 7 rfl rfl) q6 _
     (Tropic.spot_intro q9 q12 2 q6 7 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q19) (@Tropic.Mag.rootMark q9 _)) _ (@Tropic.Mag.weak q9 q12 _ q10 q6 _ (Tropic.spot_intro q9 q12 2 q6 7 rfl rfl) q4 _
     (Tropic.spot_intro q9 q12 3 q4 7 rfl rfl) q15 q20 (@Tropic.Mag.twoMark q9 _))) (@Tropic.checked q9 q12 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ q21 :) :); have q23 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q12 3 q4 7 rfl rfl) q22 :); have q27 := (fun (q7 : ¬Tropic.Cmp q9 q10 q6 q5) => have q24 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q12 0 q5 7 rfl rfl) q7 :);
     have q25 := (Tropic.Lin.plus q9 q12 false q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) q23 (Tropic.Pack.spot (Nat.pow 7 0)) q24 :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q9 _ 2 q6 7 rfl rfl) _
     (Tropic.Lin.plus _ _ _ _ _ q14 _ q25) 0 (@Tropic.checked q9 q12 _ 7 rfl rfl) q20 :) :); have q28 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q27) q20 :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q12 1 q11 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 2 q6 7 rfl rfl) (Classical.byContradiction q17) (Tropic.Step.cmp_z _ _ _ _ q19) (Tropic.Mag.rootMark q9 (Scale.v z.G)) :);
     have q30 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q12 2 q6 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 0 q5 7 rfl rfl) (Classical.byContradiction q27) q20 (Tropic.Mag.twoMark q9 (Scale.v z.G)) :);
     have q32 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q12 0 q5 7 rfl rfl) _ _ (Tropic.spot_intro q9 q12 1 q11 7 rfl rfl) q19 q28 _ (Tropic.Mag.plus _ _ _ _ q29 _ q30) q31 :); (Tropic.Mag.finish _ _ q32 :)
   exact Classical.byContradiction q33)

def prod : Shuttle c (X ×ₕ Y) (x ×ₕ y) where
  toCable := p.toCable.prod q.toCable
  num := (p.zip_prod _ _ _).trans (by rw [p.num,q.num])
  den := (p.zip_prod _ _ _).trans (by rw [p.den,q.den])

@[simp] theorem send_prod (U : X.Sub) (V : Y.Sub) :
    (p.prod q).send (U.prod V) = (p.send U).prod (q.send V) :=
  Obj.Sub.zone_injective (p.zip_prod _ _ _)

def pow (I : NSA.Obj.{0}) [z.G.Small I] :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    Shuttle c (X.pow I) (x.pow I) := by
  letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  exact {
    toCable := p.toCable.pow I
    num := by rw [Obj.pi_num (hX := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto X J), Obj.pi_num (hX := by exact fun I_1 => plot_fun fun J r x_1 a => legal_auto x J), Cable.zip_pow
                (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto X.num J), p.num]
    den := by rw [Obj.pi_den, Obj.pi_den, Cable.zip_pow (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto X.den J), p.den] }

@[simp] theorem send_pow (U : X.Sub) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).send (U.pow I) = (p.send U).pow I := by
  have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  apply Obj.Sub.zone_injective
  rw [zone, Obj.Sub.zone_pi (hA := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto X J) (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto U J),Obj.Sub.zone_pi
    (hA := by exact fun I_1 => plot_fun fun J r x_1 a => legal_auto x J) (hU := by exact fun I_1 => plot_fun fun J r_1 x_1 a => legal_auto (send p U) J)]
  exact p.zip_pow (hU := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto U.zone J)

/-- A knot ties wire spellings plainly across this shuttle pair. -/
def Knot (f : X ⟶ₕ Y) (g : x ⟶ₕ y) : Prop :=
  ∃ a : Spell f, ∃ b : Spell g, ∀ u : M.C.Pin ⊤ X.wire,
    M.C.act q.out (M.C.act a.val u) =
      M.C.act (r.upMap b.val) (M.C.act p.out u)

namespace Knot

theorem id : p.Knot p (Hom.id X) (Hom.id x) := by
  refine ⟨Spell.id X, Spell.id x, fun u => ?_⟩
  change M.C.act p.out (M.C.act (Knobs.id _) u) = M.C.act (Knobs.id _) (M.C.act p.out u)
  simp

theorem zero : p.Knot q 0 0 := by
  refine ⟨Spell.zero _ _, Spell.zero _ _, fun u => ?_⟩
  change M.C.act q.out (M.C.act 0 u) = M.C.act 0 (M.C.act p.out u)
  simp

theorem fst : (p.prod q).Knot p (Hom.fst X Y) (Hom.fst x y) := by
  refine ⟨Spell.fst .., Spell.fst .., fun u => ?_⟩
  change M.C.act p.out u.fst = (M.C.act (p.out.prod q.out) u).fst
  simp [act_prod]

theorem snd : (p.prod q).Knot q (Hom.snd X Y) (Hom.snd x y) := by
  refine ⟨Spell.snd .., Spell.snd .., fun u => ?_⟩
  change M.C.act q.out u.snd = (M.C.act (p.out.prod q.out) u).snd
  simp [act_prod]

variable {p q k} {f : X ⟶ₕ Y} {g : x ⟶ₕ y}

theorem comp {f' : Y ⟶ₕ Z} {g' : y ⟶ₕ v} (h' : q.Knot k f' g') (h : p.Knot q f g) :
    p.Knot k (f'.comp f) (g'.comp g) := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a'.comp a, b'.comp b, fun u => ?_⟩
  change M.C.act k.out (M.C.act (a'.val.comp a.val) u) =
    M.C.act (Knobs.Arr.comp (r.upMap b'.val) (r.upMap b.val)) (M.C.act p.out u)
  rw [act_comp, act_comp, h', h]

theorem pair {f' : X ⟶ₕ Z} {g' : x ⟶ₕ v} (h : p.Knot q f g) (h' : p.Knot k f' g') :
    p.Knot (q.prod k) (f.pair f') (g.pair g') := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a.pair a', b.pair b', fun u => ?_⟩
  change M.C.act (q.out.prod k.out) (M.C.act (a.val.pair a'.val) u) =
    M.C.act (Knobs.Arr.pair (r.upMap b.val) (r.upMap b'.val)) (M.C.act p.out u)
  simp [act_prod,h,h']

theorem add {f' : X ⟶ₕ Y} {g' : x ⟶ₕ y} (h : p.Knot q f g) (h' : p.Knot q f' g') :
    p.Knot q (f+f') (g+g') := by
  obtain ⟨a,b,h⟩ := h; obtain ⟨a',b',h'⟩ := h'
  refine ⟨a.add a', b.add b', fun u => ?_⟩
  change M.C.act q.out (M.C.act (a.val + a'.val) u) =
    M.C.act (r.upMap b.val + r.upMap b'.val) (M.C.act p.out u)
  erw [M.C.act_add_map a.val, M.C.act_add_map (r.upMap b.val),act_add,h,h']

/-- A knot ensures images transfer. -/
theorem image (h : p.Knot q f g) (U : X.Sub) :
    q.send (f.image U) = g.image (p.send U) := by
  obtain ⟨a,b,h⟩ := h
  apply Obj.Sub.zone_injective
  rw [←a.hom, ←b.hom, zone, Descends.zone_image, Descends.zone_image, zone, Cable.zip_sup, q.den]
  congr 1
  unfold Cable.zip
  rw [←c.drop_image,←Zone.image_comp,←Zone.image_comp]
  congr 1
  ext; simp [_root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relImage, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_rollIm, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.mem_hull, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_roll, _root_.OAI.NumberTheory.RankCircuits.HX.Descends.mem_push, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_sup, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_join, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_relPreimage, _root_.OAI.NumberTheory.RankCircuits.HX.Hom.mem_range, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_after, _root_.OAI.NumberTheory.RankCircuits.HX.Zone.mem_image, _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Sub.mem_dom,h]

end Knot

theorem eval_square (i : I) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    ∀ u : M.C.Pin ⊤ (X.pow I).wire, M.C.act p.out (u.eval i) =
    M.C.act (r.upMap (Knobs.eval (fun _ => x.wire) i)) (M.C.act (p.pow I).out u) := by
  have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
  intro u
  change _ = M.C.act (r.upMap (z.eval (fun _ => x.wire) i)) (M.C.act
    (Knobs.Arr.comp (r.fold (fun _ => x.wire)) (Knobs.block (fun _ => p.out))) u)
  rw [act_comp,←act_comp,r.eval_fold (ha := by exact fun I_1 => plot_fun fun J r x_1 a => legal_auto x.wire J) i,Pin.act_eval]
  symm
  exact Pin.eval_act_block (hW := by exact fun I_1 => plot_fun fun J r_1 x a => legal_auto X.wire J) (hZ := by exact fun I_1 => plot_fun fun J r_1 x_1 a => legal_auto (Zoom.up r x.wire) J)
    (hf := by exact fun I_1 => plot_fun fun J r_1 x_1 a => legal_auto p.out J) (C := M.C) (W := fun _ => X.wire) (Z := fun _ => r.up x.wire)

theorem Knot.eval (i : I) :
    letI : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    (p.pow I).Knot p (Hom.eval (fun _ => X) i) (Hom.eval (fun _ => x) i) :=
  by
    have : r.high.G.Small I := show r.scale.Small I from (‹z.G.Small I›).mono r.le
    exact ⟨Spell.eval .., Spell.eval .., p.eval_square i⟩

end Shuttle
end OAI.NumberTheory.EllipticRank.FQ

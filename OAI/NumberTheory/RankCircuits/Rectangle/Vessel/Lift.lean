-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port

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
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)
variable (ha : z.Valid a) (hb : z.Valid b)

variable {X Y : z.Stage} {U : X.Sub} {r c d : z.Pen p}
include hp hs hq ha

/-- Mount a square ending at a basket. -/
lemma drain_square
    {f : X.obj ⟶ₕ (z.hull₂ s p).obj} {π : U.obj ⟶ₕ Y.obj} {g : Y.obj ⟶ₕ (z.hull s p a).obj}
    {K L M : z.soil p}
    (m : Marks X U K)
    (up : Paints X (z.hull₂ s p) f (z.baseboard s) r)
    (down : Paints (X.sub U) Y π L c)
    (bot : Plot Y (z.hull s p a) g L M (z.stern s a) (z.bowtop s a) d)
    (send : r.Sends K (z.winch q ◃ z.bowtop s a))
    (eq : (z.winch q)⁻¹.pen*r = d*c) :
    Mounts f g π (z.drain s p q a) := by
  have plot := z.plot_drain hp hs hq ha
  have i := up.maps m (z.marks_basket hp hs hq ha) plot.source.le send
  exact ⟨i,(plot.paints.comp (up.subMap i) plot.low).eq_same
    (bot.paints.comp down bot.low) plot.target eq⟩

include hb

lemma drain_mount (ht : z.Live t)
    {f : (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj}
    {g : (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj}
    (up : z.Cruise₂ f r) (bot : z.Cruise g r) :
    Mounts f g (z.drain s p q a) (z.drain t p q b) :=
  z.drain_square hp ht hq hb (z.marks_basket hp hs hq ha)
    up.paints (z.plot_drain hp hs hq ha).paints bot
    ((Wind.sends ..).mpr bot.high) (Wind.comm ..)

lemma drain_change (h : z.Visa (p := p) s a b 1) :
    Mounts (Hom.id _) (z.carry s p a b 1) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.model_hull₂ hp hs).idPlot
    (z.cruise_one hp hs ha hb h)

lemma drain_ver {A} (ok : z.OK A) (h : z.Visa s a b (z.vertical p A)) :
    Mounts (z.upright₂ s p A) (z.upright s p a b A) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.cruise_upright₂ hp hs ok)
    (z.cruise_visa hp hs ha hb h (z.note_nib ..))

omit hb

lemma drain_res (l : t ≤ s) :
    Mounts (z.clipHull₂ s t p) (z.clipHull s t p a)
      (z.drain s p q a) (z.drain t p q a) :=
  z.drain_mount hp hs hq ha ha (hs.mono l) (z.plot_clipHull₂ hp hs l)
    (z.plot_clipHull hp hs ha l)

lemma drain_more {q'} (hq' : z.Seat q') (l : q ≤ q') :
    Mounts (z.upright₂ s p (z.powMat z.q ((q':ℤˢ)-(q:ℤˢ)))) (Hom.id _)
      (z.drain s p q a) (z.drain s p q' a) := by
  obtain ⟨e,k⟩ : ∃ e : ℕˢ, (q':ℤˢ)-(q:ℤˢ) = e := by
    (suffices qqq0 : ∀ {q q' : ℕ}, q ≤ q' → ∃ (e : ℕ), HSub.hSub (α := ℤ) (Nat.cast q') (Nat.cast q) = Nat.cast e from (by
        set_option backward.isDefEq.respectTransparency false in
        have qq15 := @instSubHy._proof_1 ℤ Int.instSub (hnatCast q') (hnatCast q)
        have qq35 := fun (qq1 : ShelfModel.Stage) => have qq33 := (fun (qq2 : ShelfModel.Sample → ℕ) (qq3 : Rep qq1 q qq2) => have qq6 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ qq2
          (@Transfer.Prog.models_empty qq1) qq3 :); have qq31 := (fun (qq4 : ShelfModel.Sample → ℕ) (qq5 : Rep qq1 q' qq4) => have qq7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q' _ qq4 qq6 qq5 :);
          have qq8 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ qq7 :); have qq30 := (fun (qq9 : Reidx qq1) (qq10 : ∀ (i : ShelfModel.Sample), qq2 (qq9.run i) ≤ qq4 (qq9.run i)) => have qq25 := (fun (qq11 : NSA.Obj.El
          (fixed ℕ)) (qq12 : Reidx qq9.stage) (qq13 : ShelfModel.Sample → ℕ) (qq14 : Rep qq12.stage qq11 qq13) => have qq16 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q' _ (fun i => qq4 (qq9.run (qq12.run i)))
          (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq5 qq9) qq12) :); have qq17 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q') _ qq16 :); have qq18 := (Transfer.Prog.models_push _
          (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q') _ (fun i => Nat.cast (qq4 (qq9.run (qq12.run i)))) (@Transfer.Prog.models_empty qq12.stage) qq17 :); have qq19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q _ (fun i => qq2
          (qq9.run (qq12.run i))) (@Transfer.Prog.models_empty qq12.stage) (Rep.reidx (Rep.reidx qq3 qq9) qq12) :); have qq20 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt q) _ qq19 :);
          have qq21 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ (hnatCast q) _ (fun i => Nat.cast (qq2 (qq9.run (qq12.run i)))) qq18 qq20 :); have qq22 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ qq11 _ qq13
          (@Transfer.Prog.models_empty qq12.stage) qq14 :); have qq23 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℤ instNatCastInt qq11) _ qq22 :); (Transfer.tr_eq _ _ _ (hnatCast qq11) _ _
          (Transfer.Prog.rep_read _ _ _ _ _ qq15 _ qq21) qq23 :) :); have qq26 := (@Transfer.tr_ex qq9.stage (fixed ℕ) (fun i => ℕ) (fun (e : NSA.Obj.El (fixed ℕ)) => HSub.hSub (α := Hy ℤ) (hnatCast q') (hnatCast q) = hnatCast e) (fun
          (i : ShelfModel.Sample) (e : ℕ) => HSub.hSub (α := ℤ) (Nat.cast (qq4 (qq9.run i))) (Nat.cast (qq2 (qq9.run i))) = Nat.cast e) (@Transfer.tr_std qq9.stage Type ℕ) qq25 :); have qq28 := (fun (qq27 : ShelfModel.Sample) => qqq0
          (qq10 qq27) :); (Transfer.doneBase qq9.stage _ (Transfer.finish _ _ qq26 qq28) :) :); (Transfer.dischargeProof _ _ _ l _ qq8 qq30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq31 :) :);
          (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std qq1 Type ℕ) qq33 :)
        exact Transfer.doneClose _ _ qq35); clear q hq drain_more q' hq' l; intro q q' l); exact ⟨q'-q,by omega⟩
  rw [k]
  have u := z.cruise_upright₂ hp hs (z.ok_powMat z.q e)
  have w : z.winch (p := p) q' = z.jib z.q e * z.winch q := by
    rw [winch,winch,← jib_add,←k,sub_add_cancel]
  rw [nib_pow] at u
  refine z.drain_square hp hs hq' ha (z.marks_basket hp hs hq ha)
    u.paints (z.plot_drain hp hs hq ha).paints (z.model_hull hp hs ha).idPlot ?_ ?_
  · rw [w,Wind.mul]; exact Rod.into ..
  · rw [one_mul,←Wind.pen_mul,w,mul_inv_rev,inv_mul_cancel_right]

omit hp hs hq ha in
lemma paint_proj {U : X.Sub} {K L : z.soil p} (h : Fits (X.quo U) K L) :
    Paints X (X.quo U) U.proj K 1 := by
  intro _ x y hx hy e
  exact h.paints_id (hx := hx) (hy := hy) (by
    rw [Hom.id_apply]; exact (U.proj_view x hx).symm.trans e)

omit ha

lemma drain_launch {x} (hx : z.Strip x) :
    Mounts ((z.upright₂ s p (z.powMat z.q q)).comp (z.launch₂ s p x))
      (z.launch s p x) (z.slice x p) (z.drain s p q .canon) := by
  have m := z.master_marks_film hp hx
  rw [←raise_earth] at m
  have t := (z.cruise_upright₂ hp hs (z.ok_powMat z.q q)).comp (z.plot_launch₂ hp hs hx)
  rw [mul_one,nib_pow,←winch] at t
  have b := z.plot_launch hp hs hx
  refine z.drain_square hp hs hq z.valid_canon m t.paints
    (z.paint_proj b.source) b ?_ ?_
  · exact (Rod.into ..).on (Rod.sends_one.mp b.high)
  · rw [one_mul,←Wind.pen_mul,inv_mul_cancel,Wind.pen_one]

end Boat
end OAI.NumberTheory.RankCircuits.Square

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Initial.Splice
public import OAI.NumberTheory.ShaFiniteness.Initial.Show

/-!
# Initial square
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)


theorem thin_le {s t : Stamp} (h : t.Thin s) : t ≤ s :=
  ⟨by rw [h.1]; exact fun _ x => x, h.2⟩

namespace Cutting
variable (u : Cutting)

@[implicit_reducible] def sq : OAI.NumberTheory.ShaFiniteness.Square u.d where
  W := u.W
  menu := ⊤
  slot s := u.plate s
  full s := u.full s
  V w := (u.band w).B
  neutral w := (u.band w).semistable
  ev s w := (u.band w).ev s
  ev_integral s w := u.ev_integral s w
  surj s := ⟨s.val.width, (u.band _).ev_surj s (by
    rw [screen,max_eq_left s.val.width_pos.le])⟩
  inj s w h := (u.band w).ev_inj s (by
    have k := max_le h s.val.width_pos.le; rw [screen]; (suffices q0 : max w 0 ≤ Stamp.width s.val from (by
                                                            set_option backward.isDefEq.respectTransparency false in
                                                            have q1 := @Transfer.Prog.models_empty ShelfModel.Stage.first
                                                            have q2 := @Transfer.tr_std ShelfModel.Stage.first ℝ (max w 0)
                                                            have q3 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (max w 0)) _ (fun i => max w 0) q1 q2
                                                            have q4 := @Transfer.tr_std ShelfModel.Stage.first ℝ (Stamp.width s.val)
                                                            have q5 := Transfer.Prog.models_push _ (fun ρ => ℝ) (fixed ℝ) _ (std (Stamp.width s.val)) _ (fun i => Stamp.width s.val) q3 q4
                                                            have q6 := Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q5
                                                            exact Transfer.finish _ _ q6 (fun (q7 : ShelfModel.Sample) => q0))); exact k)
  send := u.scroll
  send_integral h _ _ k := (u.tracking h k).integral
  ev_send s _ h _ _ k := (u.tracking h k).eval s
  radix q _ _ _ hd hw h := by
    obtain ⟨s⟩ := Splice.exists_of u q hd hw h.symm
    exact s.radix
  res s t := u.res s t
  rhot s t := u.rhot s t
  res_ev h w := (u.band w).res_ev (thin_le h)
  res_act h _ k := u.res_act (thin_le h) k
  rsync h := u.rsync (thin_le h)
  rhot_base h v := (u.spec (thin_le h) 0 0 v).sends
  rhot_enf h v := (u.spec_sep (thin_le h) 0 0 v).sends
  V_vol := u.vol
  slot_vol s := u.volume s

theorem eval_hot (v) (s : u.sq.menu) (w) :
    u.sq.hotEval v s w = (u.band w).ey s v :=
  ((u.band w).sync s w v).hot

def seat (s : Stamp) : u.sq.menu := ⟨s,trivial⟩

end OAI.NumberTheory.ShaFiniteness.Init.Cutting

-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Lighthouse.WheelTurn
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Bundle
public import OAI.NumberTheory.RankCircuits.Rectangle.Dock.Post

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NumberField WPrism DeskTheory Gate Gems FQ Spectrum
set_option synthInstance.maxSize 4096

namespace Production.Panel
variable {P : Production} {S R : P.Shape} (F : P.Panel S)
    {p : Nat.Primes} {A : P.Port p} {x : P.Ore R}
    (D : P.Trial A x F.Seats)

variable [PrismAPI] {s : Stamp} {u w : ℝ} {a : P.Col}
    {k : P.U} {g : R.Hom F.Sock}
    (pr : Projects x (F.lot k) g)
    (stamp : (Flyer.single P.toScenery s u w a).Print (P.item k).sku P.tix)
    (cover : P.Curtained) (l : s.b ≤ P.bar) (safe : P.Safe s D.c)
include pr stamp cover l safe

local notation "rime" => A.berth (I := P.L) s ⟨0,0⟩ D.c

lemma letter {r : A.Rod P.L P.L} (e : ℕ)
    (n : A.Note s r (fun _ => a))
    (pay : ∀ t ∈ rime, (↑(D.c.P.uu ^ e) : D.c.P.F) • r D.c t ∈ rime) :
    (↑(D.c.P.uu ^ e) : D.c.P.F) •
      (r D.c (F.wave D (F.windward g)) - F.wave D (F.leeward g))
        ∈ A.ghost s D.c ⊔ A.sea P.L D.c := by
  have eq : rime = lanes P.L (D.c.room s).lat := by simp only [_root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_shift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inf, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pull_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_sup, _root_.OAI.NumberTheory.RankCircuits.WPrism.len_lanes, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ghost.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sup_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.jib.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.send_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.penNib_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.mul_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.nib.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.wind_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.berth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inf_apply, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_inj, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.inv_apply, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust.eq_1, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_unshift, _root_.OAI.NumberTheory.RankCircuits.WPrism.lanes_le, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth.eq_1, _root_.OAI.NumberTheory.RankCircuits.Square.Cabin.berth_zero, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ghost, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.pointLe, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.earth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.gust, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.berth, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.nib, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.sea, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.jib, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.ballast, _root_.OAI.NumberTheory.RankCircuits.Square.Atlas.crates];
                                                      rfl
  obtain ⟨d,hd⟩ := Frost.exists_denomu a
  rw [uu_pow,← neg_sub _ (r D.c _),smul_neg]
  rw [eq,uu_pow] at pay
  exact neg_mem ((n D.c).duo (A.fits _ P.wf _) D.mem pay hd.1.ne' hd.2
    (F.post D pr stamp cover l safe hd))

end Production.Panel

end OAI.NumberTheory.EllipticRank.Casting

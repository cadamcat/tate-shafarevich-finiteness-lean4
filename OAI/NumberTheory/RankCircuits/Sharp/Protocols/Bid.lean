-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Swap

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {I V : Type} [Fintype I]

/-- Funding plan. u and w are entropy and height units. Rate q is the
effective bid for growth of the sum; D is a coarser bound in case
of uncertainty in initial entropy (error E). L, a spread charge,
allows both postage and sensor reserve flexibility. C is the above-cost
initial credit needed. -/
structure Bid (g : Rig P A I V) (u w q D L E C : ℝ) where
  M : ℝ
  v : I → ℝ
  θ : ℝ
  p : I → ℝ
  r : I → ℝ
  units : 0 < u ∧ 0 < w ∧ 0 ≤ D ∧ 0 ≤ L
  postage : w * g.postage = u * θ
  spread : θ ≤ L
  prices (i) : p i ≤ D
  mail : u * g.y.H g.mail ≤ M
  sensors (i : I) {γ : Type} {z : Desk P γ} {f : γ → g.β} :
    g.Standby z f → u * z.H (g.sensor i ∘ f) ≤ v i
  entropy : M + ∑ i, v i ≤ u * g.y.e + E
  liquid : w * g.y.liquid g.ticket ≤ θ * M + ∑ i, (r i + p i * v i) + C
  free : q = D ∨
    let t := g.test D (fun i => D - p i)
    q ≤ D ∧ Encoder.Free g.y t g.Y (D-q) ∧
    u * cold g.y t ≤ D * M + ∑ i, (D - p i) * v i

namespace Bid
variable {g : Rig P A I V} {u w q D L E C : ℝ} (b : Bid g u w q D L E C)


/-- Credit above reserve released in a sensor input exposure. -/
def credit (i : I) {f : γ → g.β} (t : Shot P (g.sensor i ∘ f)) :=
  w * t.r - b.p i * (u * t.e) - b.r i + L * (b.v i - u * t.e)

def Settled :=
  ∀ (i : I) {γ : Type} (f : γ → g.β) (t : Shot P (g.sensor i ∘ f)),
    g.Standby t.pre f → 0 ≤ b.credit i t

variable [Laws P] [AddCommGroup A] {x : Desk P α} {X : α → A}
         (s : Swap x X g)

def mailLoss := b.M - u * s.note.income
def loss (i) := b.v i - u * (s.shot i).e

theorem mm : 0 ≤ b.mailLoss s :=
  sub_nonneg.mpr ((mul_le_mul_of_nonneg_left s.mail_cap b.units.1.le).trans b.mail)

theorem nn (i) : 0 ≤ b.loss s i :=
  sub_nonneg.mpr (b.sensors i (s.standby i))

variable {Δ : ℝ} (h : u * combine x X g.y g.Y = u * x.e + Δ)
include h

theorem total : b.mailLoss s + ∑ i, b.loss s i ≤ Δ + E := by
  unfold mailLoss loss
  rw [Finset.sum_sub_distrib,←Finset.mul_sum]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5
   have qq2 := @Laws.toGrading _ _ qqi2 _ _ qqi4
   have qq3 := @Swap.total _ _ qqi2 _ _ α A I V qqi3 qqi4 qqi5 x X g s
   have qq7 := @entropy _ _ qqi2 S P A I V qqi3 g u w q D L E C b
   have qq10 := fun (qq1 : ¬b.M - u * s.note.income + (∑ x, b.v x - u * ∑ i, Shot.e (Swap.shot s i)) ≤ Δ + E) =>
     have qq4 : ((u * (combine x X g.y g.Y + s.note.income + ∑ i, Shot.e (Swap.shot s i))) : ℝ) = (u * (Desk.e x + Desk.e g.y)) := ((@congrArg _ ℝ _ _ (fun x => u * x) qq3) :);
     have qq5 : ((u * (combine x X g.y g.Y + s.note.income + ∑ i, Shot.e (Swap.shot s i))) : ℝ) = (u * (Desk.e x + Desk.e g.y)) := ((@congrArg _ ℝ _ _ (fun x => u * x) qq3) :);
     have qq6 : ((Δ + E) : ℝ) < (b.M - u * s.note.income + (∑ x, b.v x - u * ∑ i, Shot.e (Swap.shot s i))) := ((not_le.mp qq1) :); have qq8 : ((b.M + ∑ i, b.v i) : ℝ) ≤ (u * Desk.e g.y + E) := (qq7 :);
     (lt_irrefl _ (by linear_combination (-(1)) * qq5 + h + qq6 + qq8 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq10)

theorem cap (i) : b.loss s i ≤ Δ + E :=
  (Finset.single_le_sum (f := b.loss s) (fun j _ => b.nn s j) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_left (b.mm s)).trans (b.total s h))


theorem recovered :
    (D-q) * Δ ≤ D * b.mailLoss s + ∑ i, (D-b.p i) * b.loss s i := by
  have d : 0 ≤ D := b.units.2.2.1
  have cheap (i) := sub_nonneg.mpr (b.prices i)
  rcases b.free with e | ⟨le,free,price⟩
  · rw [show D-q = 0 from sub_eq_zero.mpr e.symm,zero_mul]
    exact add_nonneg (mul_nonneg d (b.mm s))
      (Finset.sum_nonneg fun i _ => mul_nonneg (cheap i) (b.nn s i))
  have paid := mul_le_mul_of_nonneg_left (s.warm (sub_nonneg.mpr le) d cheap free) b.units.1.le
  have eq (i) : (D-b.p i) * b.loss s i =
      (D-b.p i)*b.v i - u*((D-b.p i)*(s.shot i).e) := by
    unfold loss; ring
  unfold mailLoss
  simp_rw [eq,Finset.sum_sub_distrib,←Finset.mul_sum]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5
   have qq2 := @Laws.toGrading _ _ qqi2 _ _ qqi4
   have qq8 := fun (qq1 : ¬(D - q) * Δ ≤ D * (b.M - u * s.note.income) + (∑ x, (D - b.p x) * b.v x - u * ∑ i, (D - b.p i) * Shot.e (Swap.shot s i))) =>
     have qq3 : (((D - q) * (u * combine x X g.y g.Y)) : ℝ) = ((D - q) * (u * Desk.e x + Δ)) := ((@congrArg _ ℝ _ _ (fun x => (D - q) * x) h) :);
     have qq4 : (((D - q) * (u * combine x X g.y g.Y)) : ℝ) = ((D - q) * (u * Desk.e x + Δ)) := ((@congrArg _ ℝ _ _ (fun x => (D - q) * x) h) :);
     have qq5 : ((D * (b.M - u * s.note.income) + (∑ x, (D - b.p x) * b.v x - u * ∑ i, (D - b.p i) * Shot.e (Swap.shot s i))) : ℝ) < ((D - q) * Δ) := ((not_le.mp qq1) :);
     have qq6 : ((u * ((D - q) * combine x X g.y g.Y + D * s.note.income + ∑ i, (D - b.p i) * Shot.e (Swap.shot s i))) : ℝ) ≤ (u * (cold g.y (Rig.test g D fun i => D - b.p i) + (D - q) * Desk.e x)) := (paid :);
     (lt_irrefl _ (by linear_combination (-(1)) * qq4 + qq5 + qq6 + price : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq8)

theorem recovery :
    ∑ i, b.p i * b.loss s i ≤ q * Δ + D * E := by
  have r := b.recovered s h
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at r
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5
   have qq2 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have qq3 := @total _ _ qqi2 _ _ _ _ _ _ _ _ _ w q D L E C b qqi4 _ _ _ s _ h
   have qq4 := And.right (@And.right _ _ (@units F _ qqi2 S P A I V _ g u w q D L E C b))
   have qq5 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ qq2 qq3 (And.left qq4)
   have qq9 := fun (qq1 : ¬∑ i, b.p i * loss b s i ≤ q * Δ + D * E) => have qq6 : ((D * (mailLoss b s + ∑ i, loss b s i)) : ℝ) ≤ (D * (Δ + E)) := (qq5 :); have qq7 : ((q * Δ + D * E) : ℝ) < (∑ i, b.p i * loss b s i) := ((not_le.mp qq1) :);
     (lt_irrefl _ (by linear_combination r + qq6 + qq7 : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq9)


theorem payout :
    w * s.sum.r + ∑ i, b.credit i (s.shot i) ≤
      w * x.ht + C + q * Δ + D * E + L * (Δ + E) := by
  have eq (i) : b.credit i (s.shot i) =
      w * (s.shot i).r - (b.r i + b.p i * b.v i)
        + b.p i * b.loss s i + L * b.loss s i := by
    unfold credit loss; ring
  simp_rw [eq]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ←Finset.mul_sum,←Finset.mul_sum]
  have sr : b.θ * b.mailLoss s + L * ∑ i, b.loss s i ≤ L * (Δ+E) := by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qqi1 qqi2 qqi3 qqi4 qqi5
     have qq2 := @IsOrderedRing.toMulPosMono _ _ _ instIsOrderedRing
     have qq3 := @spread _ _ qqi2 S P A I V qqi3 g u w q D L E C b
     have qq4 := @mm _ _ qqi2 _ _ α A I V qqi3 g u w q D L E C b qqi4 qqi5 x X s
     have qq5 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ qq2 qq3 qq4
     have qq7 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
     have qq8 := @total _ _ qqi2 _ _ _ _ _ _ _ _ _ w q D L E C b qqi4 _ _ _ s _ h
     have qq9 := And.right (@And.right _ _ (@units F _ qqi2 S P A I V _ g u w q D L E C b))
     have qq10 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ qq7 qq8 (And.right qq9)
     have qq14 := fun (qq1 : ¬b.θ * mailLoss b s + L * ∑ i, loss b s i ≤ L * (Δ + E)) => have qq6 : ((b.θ * mailLoss b s) : ℝ) ≤ (L * mailLoss b s) := (qq5 :);
       have qq11 : ((L * (mailLoss b s + ∑ i, loss b s i)) : ℝ) ≤ (L * (Δ + E)) := (qq10 :); have qq12 : ((L * (Δ + E)) : ℝ) < (b.θ * mailLoss b s + L * ∑ i, loss b s i) := ((not_le.mp qq1) :);
       (lt_irrefl _ (by linear_combination qq6 + qq11 + qq12 : (0 : ℝ) < 0) :)
     exact Classical.byContradiction qq14)
  unfold mailLoss at sr
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2 qqi3 qqi4 qqi5
   have qq2 := @Laws.toGrading _ _ qqi2 _ _ qqi4
   have qq3 := @liquid _ _ qqi2 S P A I V qqi3 g u w q D L E C b
   have qq5 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have qq6 := @Swap.expense _ _ qqi2 _ _ α A I V qqi3 qqi4 qqi5 x X g s
   have qq7 := And.left (@And.right _ _ (@units F _ qqi2 S P A I V _ g u w q D L E C b))
   have qq8 := @mul_le_mul_of_nonneg_left _ _ _ _ _ _ _ qq5 qq6 (LT.lt.le qq7)
   have qq10 := @postage _ _ qqi2 S P A I V qqi3 g u w q D L E C b
   have qq11 := @congrArg _ ℝ _ _ (fun x_1 => x_1 * s.note.income) qq10
   have qq14 := @recovery _ _ qqi2 _ _ _ _ _ _ _ _ _ w q D L E C b qqi4 _ _ _ s _ h
   have qq18 := fun (qq1 : ¬w * s.sum.r + (w * ∑ i, Shot.r (Swap.shot s i) - ∑ x, (b.r x + b.p x * b.v x) + ∑ x_1, b.p x_1 * loss b s x_1 + L * ∑ i, loss b s i) ≤ w * Desk.ht x + C + q * Δ + D * E + L * (Δ + E)) =>
     have qq4 : ((w * Desk.liquid g.y g.ticket) : ℝ) ≤ (b.θ * b.M + ∑ i, (b.r i + b.p i * b.v i) + C) := (qq3 :);
     have qq9 : ((w * (s.sum.r + g.postage * s.note.income + ∑ i, Shot.r (Swap.shot s i))) : ℝ) ≤ (w * (Desk.ht x + Desk.liquid g.y g.ticket)) := (qq8 :);
     have qq12 : ((w * g.postage * s.note.income) : ℝ) = (u * b.θ * s.note.income) := (qq11 :); have qq13 : ((w * g.postage * s.note.income) : ℝ) = (u * b.θ * s.note.income) := (qq11 :);
     have qq15 : ((∑ x_1, b.p x_1 * loss b s x_1) : ℝ) ≤ (q * Δ + D * E) := (qq14 :);
     have qq16 : ((w * Desk.ht x + C + q * Δ + D * E + L * (Δ + E)) : ℝ) < (w * s.sum.r + (w * ∑ i, Shot.r (Swap.shot s i) - ∑ x, (b.r x + b.p x * b.v x) + ∑ x_1, b.p x_1 * loss b s x_1 + L * ∑ i, loss b s i)) := ((not_le.mp qq1) :);
     (lt_irrefl _ (by linear_combination qq4 + qq9 + (-(1)) * qq13 + qq15 + qq16 + sr : (0 : ℝ) < 0) :)
   exact Classical.byContradiction qq18)

theorem payout_settled (ok : b.Settled) :
    w * s.sum.r ≤ w * x.ht + C + q * Δ + D * E + L * (Δ + E) :=
  (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    ok i _ (s.shot i) (s.standby i))).trans (b.payout s h)

end Bid

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits

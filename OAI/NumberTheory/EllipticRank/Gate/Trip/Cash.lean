-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Lineup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical

open Theater Frame

open OAI.NumberTheory.RankCircuits.Spectrum

open IPC
namespace Script.Play
variable {t : Script} {r : Shard} (q : Play t r)

variable (m : q.cast.Meets)
open _root_.OAI.NumberTheory.EllipticRank.Inv

lemma cost {F : t.Frame r} {a : Shape (t.g r)} {x : F.Track a} {p}
    (l : Matched x p) : p.ht ≤ (q.trip m).spent F.τ := by
  apply le_sub_iff_add_le.mpr
  change p.ht + ∑ v : t.retain, wt t.K * F.τ.earned v.val ≤ _
  rw [← Finset.mul_sum,Finset.sum_coe_sort]
  exact l.cost t.retain

/-- Coupon noise uses plain slots only. -/
def Soft (d : Coupon (t.cat r) t.roll) := ∀ i, t.plain r (d.noise.slots.slot i)

lemma soft {d} (h : q.cast.Accept d) : Soft d := by
  cases h with
  | award => exact fun _ => trivial
  | pad => exact nofun

variable (d : Coupon (t.cat r) t.roll) (s : Soft d)
include s

lemma listen_msg (z : (q.trip m).Fresh d.noise.slots) (w) :
    (q.trip m).label d.noise.ctx z w = q.supplier.msg d (z.sym w) :=
  congrArg d.noise.ctx.symbols.symm
    (funext fun i => congrFun (q.plain (s i) (z.seat i)) w)

lemma point_cash {F : t.Frame r} (x : F.Track d.src)
    (z : (q.trip m).Fresh d.noise.slots) (fresh : Disjoint F.τ.roots z.roots)
    {p} (l : Matched x p) (i) :
    (q.supplier.invoice d).ask i p ≤
      (F.τ.enlarge z.roots).H (F.deck + tap z.sym)
        (fun w r => d.test i (x.sig w r, (q.trip m).label d.noise.ctx z w r)) := by
  let b := q.supplier.bill d
  let w : b.Screen := z
  simp only [q.listen_msg m d s]
  change b.receipt.ask i p ≤
      (F.τ.enlarge z.roots).H _ (fun u => b.eat i (x.sig u,w.fog u))
  rw [← Hw_batch z F.good fresh ((left_Lw x.live).map₂ (right_Lw w.display.live)
      (fun u v => b.eat i (u,v))), Receipt.ask,← b.eat_deck]
  exact l.fee w.display fresh _

omit s in
private lemma settle {L H c u v S fee spent : ℝ} (nn : 0 ≤ 2*L)
    (h : -c + L*H - 2*L*u ≤ S + fee) (e : u ≤ v) (p : c ≤ spent) :
    L*H - 2*L*v - S - fee ≤ spent := by
  linarith only [h,p,mul_le_mul_of_nonneg_left e nn]

/-- To pay in frame, cash the track and compare with fresh noise. -/
lemma pay {fee}
    (h : ∀ p, (q.supplier.invoice d).score p ≤ d.S + fee)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck d fee := by
  intro f tune live z fresh
  let x : F.Track d.src := ⟨f,tune,live⟩
  obtain ⟨p,l⟩ := Matched.obtain x
  have i := h p
  rw [Receipt.score,l.entropy] at i
  exact settle (L := t.I.L) (by (set_option backward.isDefEq.respectTransparency false in
                                 have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                 let qq3 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 have qq4 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                 have qq5 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq6 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                 have qq7 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                   (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq4 (@Cash.Proof.hpos ℝ qq3 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨2, 0, 0⟩) rfl) qq5 qq6
                                 have qq8 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq9 := @Cash.Proof.aLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                 have qq10 := Cash.L.assemble _ _ _ _ _ _ qq7 qq7 (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨8, 0, 0⟩) rfl) qq8 qq9
                                 have qq11 := @Cash.L.linkAtom ℝ qq3 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                 have qq12 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq13 := Cash.L.assemble _ _ _ _ _ _ qq10 qq11 (@Cash.Proof.hpos ℝ qq3 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq3 (⟨15625, 0, 0⟩) rfl) qq12 (@Cash.Proof.ajs ℝ _ _ _)
                                 have qq14 := @Cash.Proof.epsL ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                 have qq15 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) qq14 (@Eq.refl Bool true)
                                 have qq16 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq3 2) (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq15
                                 have qq17 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 have qq18 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ qq3) (Cash.Proof.normNeg _ _ _ qq16 qq17) (@Cash.Proof.azl ℝ _ _)
                                 have qq20 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have qq21 := @Cash.Proof.epsR ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps)
                                 have qq22 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq21 (@Eq.refl Bool true)
                                 have qq24 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq25 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 0⟩) rfl)
                                 have qq26 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) qq24 qq25
                                 have qq27 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                 have qq28 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq3 1000000) qq27
                                 have qq29 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq3 t.I.L) qq28 (@Cash.Proof.ajs ℝ _ _ _)
                                 have qq30 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq29 (And.left (Dial.pay t.toDial))
                                 have qq31 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                 have qq32 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq33 := Cash.Proof.both _ _ _ _ _ _ _ qq31 qq32 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                 have qq34 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq35 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq21 rfl
                                 have qq36 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                 have qq37 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq3 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq34 qq35 qq36) (Cash.L.negD _ _ 5 qq33 (Cash.L.packD _ _ qq30))
                                 have qq38 := @Cash.Proof.cLeaf ℝ qq3 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq39 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre t.I.L 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                 have qq40 := Cash.Proof.both _ _ _ _ _ _ _ qq38 qq39 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                 have qq41 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq3 Cash.Proof.eps) rfl
                                 have qq42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq21 rfl
                                 have qq43 := @Cash.Proof.aj ℝ qq3 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))
                                 have qq44 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq3 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq41 qq42 qq43) (Cash.L.negD _ _ _ qq40 qq37)
                                 have qq45 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have qq46 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                 have qq47 := @Cash.Proof.cLeaf ℝ qq3 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have qq48 := Cash.Proof.both _ _ _ _ _ _ _ qq46 qq47 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                 have qq49 := Cash.Proof.both _ _ _ _ _ _ _ qq45 qq48 (@Cash.Proof.azl ℝ qq3 Cash.Proof.z)
                                 have qq50 := @Cash.L.topD ℝ qq3 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
                                   ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (Cash.Proof.pre t.I.L 1 Cash.Proof.eps))) 1 Cash.Proof.eps))))
                                 have qq52 := fun (qq1 : ¬0 ≤ 2 * t.I.L) => have qq19 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq18 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq23 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ qq3
                                   (⟨1, 0, 1⟩) rfl) qq22 (Cash.L.negD _ _ 1 qq20 (Cash.L.packD _ _ qq19)) :);
                                   (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) qq13 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                      (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq23 qq26 qq44
                                      (Cash.L.negD _ _ _ qq49 qq50) rfl :)
                                 exact Classical.byContradiction qq52)) i
    (Finset.expect_le_expect fun _ _ => q.point_cash m d s x z fresh l _)
    (q.cost m l)

omit s

/-- Redeem up to I.H coupons together via ledger. -/
lemma pay_lot [WAPI] [PrismAPI] (h : t.toTheater.House)
    (l : SlotList (Coupon (t.cat r) t.roll)) (good : l.All q.cast.Accept)
    (len : (l.size : ℝ) ≤ t.I.H)
    (F : t.Frame r) :
    (q.trip m).Pay F.τ F.deck (Coupon.pi l.slot)
      (l.total fun d => t.I.fee d.src.vol) :=
  q.pay m (Coupon.pi l.slot) (fun i => q.soft (good i.1) i.2)
    (q.supplier.ledger h.rolling h.social l.slot (by exact_mod_cast len)
      (fun j => q.honors (good j))) F

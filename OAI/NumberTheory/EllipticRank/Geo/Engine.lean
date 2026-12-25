-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Geo.Funnels

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.EllipticRank.Geo

namespace Rise
open scoped Stage Shape Classical
variable {p : Stage} (r : Rise p)

namespace Turn

def mainNext (t : Turn) (digit bit : ℕ) :=
  match t with
  | .take => 2*digit + bit
  | .keep => digit
  | .emit => digit / 2

def extraNext (t : Turn) (a digit : ℕ) :=
  match t with
  | .take => a / 2
  | .keep => a
  | .emit => 2*a + digit%2

def pair (t : Turn) (a digit : ℕ) :=
  (t.mainNext digit (a % 2), t.extraNext a digit)

theorem pair_inj {t : Turn} {a b x y} (e : t.pair a x = t.pair b y) : a = b ∧ x = y := by
  cases t <;> simp [pair,mainNext,extraNext] at e <;> omega

theorem pair_ok {t : Turn} {a depth x m} (ha : a < depth) (hx : x < m) :
    (t.pair a x).1 < t.main m ∧ (t.pair a x).2 < t.extra depth := by
  cases t <;> dsimp [pair,mainNext,extraNext,main,extra] <;> omega

end Turn

def divby (i : ℕ) : ℝ := r.rate * r.width i

def ticket (i s : ℕ) (k : Fin p.K) : ℕ := k.val * r.width i + s

def stamp (i s : ℕ) (k : Fin p.K) : ℕ := ⌊r.ticket i s k / r.divby i⌋₊

def digit (i s : ℕ) (k : Fin p.K) : ℕ := r.ticket i s k % r.buckets (r.width i)

/-- y index given z index and main state. Essentially arithmetic coding
(bucket the flattened integer ticket into intervals). -/
def send (i s : ℕ) (k : Fin p.K) : Fin r.T := ⟨min (r.stamp i s k) (r.T-1), by
  have := NeZero.pos r.T
  omega⟩

def live (i : ℕ) (v : ℕ × ℕ) := v.1 < r.width i ∧ v.2 < r.depth i

/-- Register update; modulus saves enough information. -/
def step (i : ℕ) (v : ℕ × ℕ) (k : Fin p.K) : ℕ × ℕ :=
  (r.mode i).pair v.2 (r.digit i v.1 k)

variable {i s t : ℕ} {k l : Fin p.K}

theorem divby_rule (i) : r.divby i = r.rate * r.width i := rfl

set_option maxHeartbeats 4000000 in
theorem digit_ok (i s k) : r.digit i s k < r.buckets (r.width i) :=
  Nat.mod_lt _ (by (set_option backward.isDefEq.respectTransparency false in
                    let q2 := buckets r (width r i)
                    let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                    have q4 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                    have q5 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q4
                    have q6 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q5 rfl
                    have q8 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q4
                    have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q8 rfl
                    have q11 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q4
                    have q12 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q11 rfl
                    have q14 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q4
                    have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q14 rfl
                    have q17 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q4
                    have q18 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q17 rfl
                    have q20 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q4
                    have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q20 rfl
                    have q23 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q4
                    have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q23 rfl
                    have q26 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q4
                    have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q26 rfl
                    have q29 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q4
                    have q30 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q29 rfl
                    have q32 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q4
                    have q33 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q32 rfl
                    have q35 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q4
                    have q36 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q35 rfl
                    have q38 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q4
                    have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
                    have q41 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q4
                    have q42 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                    let q44 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                    let q45 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q44
                    have q46 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q45
                    let q48 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                    let q49 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q48
                    have q50 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q49
                    have q51 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q52 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨16, 0, 0⟩) rfl
                    have q53 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                    have q54 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q4 rfl
                    have q55 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩)
                      (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                    have q56 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                    have q57 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q4 rfl
                    have q58 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                      (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                    have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q51 q51 q53 q53 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q4 rfl)
                      (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q51 q51 q53 q53 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q4 rfl)
                      (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q56 q56 q57 q58
                    have q60 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q51 q52 q53 q54 q55
                    have q61 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨32, 0, 0⟩) rfl
                    have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q4 rfl
                    have q63 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩)
                      (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                    have q64 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q60 q60 q61 q61 q62 q63
                    have q65 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1024, 0, 0⟩) rfl
                    have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q4 rfl
                    have q67 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩)
                      (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                    have q68 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q64 q64 q65 q65 q66 q67
                    have q69 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1048576, 0, 0⟩) rfl
                    have q70 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q4 rfl
                    have q71 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩)
                      (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                    have q72 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q68 q68 q69 q69 q70 q71
                    have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                    have q74 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q49 (RankCircuits.Cash.Proof.leaf
                      ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q49 q73 (@RankCircuits.Cash.Proof.azl ℝ q3 q49)
                    have q75 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1099511627776, 0, 0⟩) rfl
                    have q76 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q4 rfl
                    have q77 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                    have q78 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q75 q76 (RankCircuits.Cash.L.packD _ _ q77)
                    have q79 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 1099511627775⟩) rfl
                    have q80 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast p.n)
                    have q81 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 2)
                    have q82 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q4 rfl
                    have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q81 q82
                    have q84 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q83 q57
                    have q85 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.normNat ℝ q3 2) q54
                    have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q62
                    have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q66
                    have q88 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q87 q70
                    have q89 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                    have q90 := @RankCircuits.Cash.Proof.ajs ℝ q3 q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q91 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 (RankCircuits.Cash.Proof.normNeg _ _ _ q88 q89) q90
                    have q92 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q91 (Stage.lower p)
                    have q93 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q48 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q94 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                    have q95 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q93 q94
                    have q96 := RankCircuits.Cash.L.negD _ _ 5 q95 (RankCircuits.Cash.L.packD _ _ q92)
                    have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q4 rfl
                    have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) rfl
                    have q99 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q97 q98 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                    have q100 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q79 q99 q96
                    have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q48 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                    have q103 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q102 q94
                    have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q4 rfl
                    have q105 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q48) rfl
                    have q106 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q49
                    have q107 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q104 q105 q106
                    have q108 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q75 q107 (RankCircuits.Cash.L.negD _ _ _ q103 q100)
                    have q109 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩)
                      (⟨40, 0, 0⟩) rfl
                    let q110 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q49) 1 RankCircuits.Cash.Proof.eps)
                    have q111 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q109 (@RankCircuits.Cash.Proof.azr ℝ q3 q110)
                    have q112 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                    have q114 := fun (q47 : RankCircuits.Cash.L.D q49 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q50 q72 q74 q111 _ _ _ _ q47 q78 q108 q112 (@Eq.refl Bool true)
                    have q115 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Stage.N p)
                    have q116 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q117 := @RankCircuits.Cash.Proof.aj ℝ q3 q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44)
                    have q118 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q80 (RankCircuits.Cash.Proof.normNeg _ _ _ q115 q116) q117
                    have q119 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q118 (Stage.cast_N p)
                    have q120 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q121 := @RankCircuits.Cash.Proof.left1 ℝ _ q49 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q45 RankCircuits.Cash.Proof.z q49 q120 (@RankCircuits.Cash.Proof.azr ℝ q3 q49)
                    let q122 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q45) 1 RankCircuits.Cash.Proof.eps
                    have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q122 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q124 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q123 (@RankCircuits.Cash.Proof.azr ℝ q3 q110)
                    have q125 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q110 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q122))
                    have q127 := fun (q43 : RankCircuits.Cash.L.D q45 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q50 q46 q121 q124 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q114) q43 (RankCircuits.Cash.L.packD _ _ q119) q125
                      (@Eq.refl Bool true)
                    have q129 := fun (q40 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q42 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q127) (RankCircuits.Cash.L.refute _ _ q127) q40 rfl
                    have q131 := fun (q37 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q39 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q129) (RankCircuits.Cash.L.refute _ _ q127) q37 rfl
                    have q133 := fun (q34 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q36 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q131) (RankCircuits.Cash.L.refute _ _ q131) q34 rfl
                    have q135 := fun (q31 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q33 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q133) (RankCircuits.Cash.L.refute _ _ q127) q31 rfl
                    have q137 := fun (q28 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q30 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q135) (RankCircuits.Cash.L.refute _ _ q135) q28 rfl
                    have q139 := fun (q25 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q137) (RankCircuits.Cash.L.refute _ _ q127) q25 rfl
                    have q141 := fun (q22 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q24 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q139) (RankCircuits.Cash.L.refute _ _ q139) q22 rfl
                    have q143 := fun (q19 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q141) (RankCircuits.Cash.L.refute _ _ q127) q19 rfl
                    have q145 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q18 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q143) (RankCircuits.Cash.L.refute _ _ q143) q16 rfl
                    have q147 := fun (q13 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q145) (RankCircuits.Cash.L.refute _ _ q145) q13 rfl
                    have q149 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q12 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q147) (RankCircuits.Cash.L.refute _ _ q127) q10 rfl
                    have q151 := fun (q7 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _
                      (RankCircuits.Cash.L.refute _ _ q149) (RankCircuits.Cash.L.refute _ _ q149) q7 rfl
                    let q153 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                    have q154 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q153
                    let q156 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                    let q157 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q156
                    have q158 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q157
                    let q160 : ℝ := Nat.cast (width r i)
                    let q161 := RankCircuits.Cash.Proof.pre q160 1 RankCircuits.Cash.Proof.eps
                    let q162 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q161
                    let q164 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                    let q165 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                    have q166 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q165
                    have q167 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q168 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨11, 0, 19⟩) rfl
                    have q169 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 0⟩) rfl
                    have q170 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q4 rfl
                    have q171 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                    have q172 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl
                    have q173 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q4 rfl
                    have q174 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                      (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                    have q175 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q51 q51 q53 q53 q82 q174
                    have q176 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q177 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q175 q171 q56 q172 q173 q176
                    have q178 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩)
                      (⟨2, 0, 0⟩) rfl
                    have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                      (⟨1, 0, 0⟩) rfl
                    have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q178 q179 q94
                    have q181 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                      ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                    have q182 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q180 q181
                    have q183 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q167 q177 q168 q169 q170 q182
                    have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                    have q185 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q184 (@RankCircuits.Cash.Proof.azl ℝ q3 q165)
                    have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                      (⟨1, 0, 0⟩) rfl
                    have q187 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                      (⟨0, 2, 0⟩) rfl
                    have q188 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                      (⟨0, 1, 0⟩) rfl
                    have q189 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q187 q188 q94
                    have q190 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q165) 1 RankCircuits.Cash.Proof.eps))
                    have q191 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q189 q190
                    have q192 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q191 q186 q190
                    have q193 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q4 rfl
                    have q194 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q168 q193 (RankCircuits.Cash.L.packD _ _ q77)
                    have q195 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q164 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                    have q196 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q101 q195 q94
                    have q197 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 10⟩) rfl
                    have q198 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q199 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q184 q198 q94
                    have q200 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                    have q201 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                    have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q4 rfl
                    have q203 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 20) q202
                    have q204 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q4 rfl
                    have q205 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 11) q203 q204
                    have q206 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 11 20) q205
                    have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                    have q208 := @RankCircuits.Cash.Proof.ajs ℝ q3 q165 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                    have q209 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q206 q207) q208
                    have q210 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q209 (And.left (@rate_rule p r))
                    have q211 := RankCircuits.Cash.L.negD _ _ 5 q199 (RankCircuits.Cash.L.packD _ _ q210)
                    have q212 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q4 rfl
                    have q213 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q164) rfl
                    have q214 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q164)
                    have q215 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q212 q213 q214
                    have q216 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q197 q215 q211
                    have q217 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q4 rfl
                    have q218 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q164) rfl
                    have q219 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q165
                    have q220 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q217 q218 q219
                    have q221 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q168 q220 (RankCircuits.Cash.L.negD _ _ _ q196 q216)
                    have q223 := fun (q163 : RankCircuits.Cash.L.D q165 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q166 q183 q185 q192 _ _ _ _ q163 q194 q221 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                    let q225 := RankCircuits.Cash.Proof.pre (rate r) 1 q161
                    let q226 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225
                    have q227 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q226
                    have q228 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _
                      (@RankCircuits.Cash.Proof.normZero ℝ _) q94) (@RankCircuits.Cash.Proof.azr ℝ _ _)) (@RankCircuits.Cash.Rules.natNonneg ℝ q3 q2)
                    have q230 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast q2)
                    let q231 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
                    have q232 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q233 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q231
                    have q234 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normNatZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q230 q232) (@RankCircuits.Cash.Proof.azl ℝ q3 q233)
                    have q236 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q231 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q239 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q3 q161)
                    have q240 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q239 rfl
                    have q241 := @RankCircuits.Cash.Proof.normMul ℝ _ (rate r) q160 q165 q162 q226 (@RankCircuits.Cash.Proof.normAtom ℝ q3 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ q3 q160) q240
                    have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    let q243 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225
                    have q244 := @RankCircuits.Cash.Proof.normNeg ℝ _ (rate r * q160) q226 q243 q241 q242
                    have q245 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q230 q244 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q243)
                    have q246 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q245 (@And.left _ _ (@buckets_range p r _))
                    have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q231
                    have q249 := @RankCircuits.Cash.Proof.both ℝ _ q243 q248 q226 q233 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q247 q232 q94
                    have q250 := RankCircuits.Cash.L.negD _ _ 5 q249 (RankCircuits.Cash.L.packD _ _ q246)
                    have q251 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q248
                    have q252 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q236 (@RankCircuits.Cash.Proof.azr ℝ q3 q226)
                    let q253 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q248) 1 RankCircuits.Cash.Proof.eps
                    have q254 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q253 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q255 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q226) 1 RankCircuits.Cash.Proof.eps
                    let q256 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q255
                    have q257 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q254 (@RankCircuits.Cash.Proof.azl ℝ q3 q256)
                    have q258 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q253 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q259 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q255 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q260 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q253
                    let q261 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q255
                    have q262 := @RankCircuits.Cash.Proof.both ℝ _ q260 q261 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q253) q256 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q258 q259 q94
                    have q263 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q260 q261)
                    have q267 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) q94
                    have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q160) q267 (@RankCircuits.Cash.Proof.azr ℝ q3 q162)
                    have q269 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (width r i)
                    have q270 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 q269
                    have q272 := fun (q266 : RankCircuits.Cash.L.D q226 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q240 _ 5 _ (RankCircuits.Cash.L.refute _ _ q223) (RankCircuits.Cash.L.packD _ _ q270) q266 rfl
                    have q276 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (Stage.A p))
                    have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q278 := @RankCircuits.Cash.Proof.aj ℝ q3 q162 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q156)
                    have q279 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 q160) (RankCircuits.Cash.Proof.normNeg _ _ _ q276 q277) q278
                    have q280 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q279 (And.left (@width_rule p r i))
                    have q281 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q161 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q282 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q283 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q281 q282 q94
                    have q284 := RankCircuits.Cash.L.negD _ _ 5 q283 (RankCircuits.Cash.L.packD _ _ q280)
                    have q285 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q162
                    have q286 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q161 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    have q287 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q161) q157 q162 RankCircuits.Cash.Proof.z q157 q286 (@RankCircuits.Cash.Proof.azl ℝ q3 q157)
                    let q288 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q162) 1 RankCircuits.Cash.Proof.eps
                    have q289 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q288 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q290 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q157) 1 RankCircuits.Cash.Proof.eps
                    let q291 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q290
                    have q292 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q289 (@RankCircuits.Cash.Proof.azr ℝ q3 q291)
                    have q293 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q291 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q288))
                    have q296 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q276 q267 (@RankCircuits.Cash.Proof.azr ℝ q3 q157)
                    have q297 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (Stage.A p)
                    have q298 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q296 q297
                    have q300 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q115) q42
                    have q301 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q300 q115 q39
                    have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q36
                    have q303 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q302 q115 q33
                    have q304 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q303 q30
                    have q305 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q304 q115 q27
                    have q306 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q305 q24
                    have q307 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q306 q115 q21
                    have q308 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q307 q18
                    have q309 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q308 q15
                    have q310 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q309 q115 q12
                    have q311 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q310 q9
                    have q312 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q311 q6
                    have q313 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q312 (RankCircuits.Cash.Proof.normNeg _ _ _ q276 q277) (@RankCircuits.Cash.Proof.aj ℝ _ q153 _)
                    have q314 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q313 (Stage.cast_A p)
                    have q315 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q282 (@RankCircuits.Cash.Proof.azr ℝ q3 q153)
                    have q316 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q290 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q317 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q153) 1 RankCircuits.Cash.Proof.eps
                    let q318 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q317
                    have q319 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q316 (@RankCircuits.Cash.Proof.azl ℝ q3 q318)
                    have q320 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q290 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                    have q321 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q317 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                    let q322 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q317
                    have q323 := @RankCircuits.Cash.Proof.both ℝ _ q291 q322 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q290) q318 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q320 q321 q94
                    have q324 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q291 q322)
                    have q328 := fun (q1 : ¬0 < q2) => have q229 := (@RankCircuits.Cash.Proof.sendCmp ℝ q3 ℕ (RankCircuits.Cash.embeddingNat ℝ) RankCircuits.Cash.Proof.Kind.ge q2 0 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                      have q235 := (RankCircuits.Cash.Proof.certify _ _ _ _ q234 q229 :); have q237 := (RankCircuits.Cash.L.negD _ _ 5 q236 (RankCircuits.Cash.L.packD _ _ q235) :); have q238 := (RankCircuits.Cash.L.intersect _ 5 6
                      (RankCircuits.Cash.L.packD _ _ q228) q237 :); have q265 := (fun (q224 : RankCircuits.Cash.L.D q226 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q227 q251 q252 q257 _ _ 6 7 q224 q238 q250
                      (RankCircuits.Cash.L.negD _ _ _ q262 q263) (@Eq.refl Bool true) :); have q273 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q265) (RankCircuits.Cash.L.refute _ _ q272) :); have q275 := (fun
                      (q159 : RankCircuits.Cash.L.D q162 (nat_lit 3)) => RankCircuits.Cash.L.Product.conflict _ _ _ q240 _ _ _ (RankCircuits.Cash.L.refute _ _ q223) q159 q273 (@Eq.refl Bool true) :); have q295 := (fun
                      (q155 : RankCircuits.Cash.L.D q157 (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q158 q285 q287 q292 _ _ 6 _ q155 (RankCircuits.Cash.L.refute _ _ q275) q284 q293 (@Eq.refl Bool true) :);
                      have q299 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q295) (RankCircuits.Cash.L.packD _ _ q298) :); have q326 := (fun (q152 : RankCircuits.Cash.L.D q153 3) =>
                      RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q154 q158 q315 q319 _ _ 4 7 q152 q299 (RankCircuits.Cash.L.packD _ _ q314) (RankCircuits.Cash.L.negD _ _ _ q323 q324) (@Eq.refl Bool true) :);
                      (RankCircuits.Cash.L.Product.conflict _ _ _ q6 _ _ _ (RankCircuits.Cash.L.refute _ _ q151) (RankCircuits.Cash.L.refute _ _ q151) (RankCircuits.Cash.L.refute _ _ q326) rfl :)
                    exact Classical.byContradiction q328))

theorem step_live {v} (h : r.live i v) (k) : r.live (i+1) (r.step i v k) := by
  rw [live,width_succ,depth_succ]
  exact Turn.pair_ok h.2 (r.digit_ok ..)

set_option maxHeartbeats 4000000 in
theorem send_stamp (hs : s < r.width i) (k) :
    (r.send i s k).val = r.stamp i s k := by
  have e : r.T * r.divby i = p.K * (r.width i : ℝ) := by
    rw [divby, rate]
    field_simp [show (r.T : ℝ) ≠ 0 by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                       have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                       let q4 : ℝ := Nat.cast (Stage.A p)
                                       have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 250 250 q3) rfl
                                       have q7 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 125 125 q3) rfl
                                       have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 124 1 q3) rfl
                                       have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 62 62 q3) rfl
                                       have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 31 31 q3) rfl
                                       have q15 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 30 1 q3) rfl
                                       have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 15 15 q3) rfl
                                       have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 14 1 q3) rfl
                                       have q21 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 7 7 q3) rfl
                                       have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 6 1 q3) rfl
                                       have q25 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 3 3 q3) rfl
                                       have q27 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 2 1 q3) rfl
                                       have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preB q4 _ _ _ 1 1 q3) rfl
                                       let q31 := RankCircuits.Cash.Proof.pre q4 1 RankCircuits.Cash.Proof.eps
                                       let q32 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q31
                                       let q33 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                       have q34 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q33
                                       have q35 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q32
                                       have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                       have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                       have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                       have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                       have q43 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                       have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q43 rfl
                                       have q46 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                       have q47 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q46 rfl
                                       have q49 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                       have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q49 rfl
                                       have q52 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                       have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q52 rfl
                                       have q55 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                       have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q55 rfl
                                       have q58 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                       have q59 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q58 rfl
                                       have q61 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                       have q62 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q61 rfl
                                       have q64 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                       have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q64 rfl
                                       have q67 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                       have q68 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q67 rfl
                                       have q70 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                       have q71 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
                                       have q73 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                       have q74 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q73 rfl
                                       let q76 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                       let q77 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                                       have q78 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q77
                                       let q80 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                       let q81 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q80
                                       have q82 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q81
                                       have q83 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q84 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                       have q85 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                       have q86 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                       have q87 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                       have q88 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                       have q89 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                       have q90 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                       have q91 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q83 q83 q85 q85 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q83 q83 q85 q85 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                         (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q88 q88 q89 q90
                                       have q92 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q91 q83 q84 q85 q86 q87
                                       have q93 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                       have q94 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                       have q95 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                       have q96 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q92 q92 q93 q93 q94 q95
                                       have q97 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                       have q98 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                       have q99 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                         (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                       have q100 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q96 q96 q97 q97 q98 q99
                                       have q101 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                       have q102 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                       have q103 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                       have q104 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q100 q100 q101 q101 q102 q103
                                       have q105 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                       have q106 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q81 (RankCircuits.Cash.Proof.leaf
                                         ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q81 q105 (@RankCircuits.Cash.Proof.azl ℝ q2 q81)
                                       have q107 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                       have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                       have q109 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                       have q110 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q107 q108 (RankCircuits.Cash.L.packD _ _ q109)
                                       have q111 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                       have q112 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                       have q113 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                       have q114 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                       have q115 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q113 q114
                                       have q116 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q115 q89
                                       have q117 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q116 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q86
                                       have q118 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q117 q94
                                       have q119 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q118 q98
                                       have q120 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q119 q102
                                       have q121 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                       have q122 := @RankCircuits.Cash.Proof.ajs ℝ q2 q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q123 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q112 (RankCircuits.Cash.Proof.normNeg _ _ _ q120 q121) q122
                                       have q124 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q123 (Stage.lower p)
                                       have q125 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q80 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q126 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                       have q127 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q105 q125 q126
                                       have q128 := RankCircuits.Cash.L.negD _ _ 5 q127 (RankCircuits.Cash.L.packD _ _ q124)
                                       have q129 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                       have q130 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q80) rfl
                                       have q131 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q129 q130 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                       have q132 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q111 q131 q128
                                       have q133 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q80 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                       have q135 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q134 q126
                                       have q136 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                       have q137 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q80) rfl
                                       have q138 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q81
                                       have q139 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q136 q137 q138
                                       have q140 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q107 q139 (RankCircuits.Cash.L.negD _ _ _ q135 q132)
                                       have q141 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                       let q142 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q81) 1 RankCircuits.Cash.Proof.eps)
                                       have q143 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q141 (@RankCircuits.Cash.Proof.azr ℝ q2 q142)
                                       have q144 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q142 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                         (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                       have q146 := fun (q79 : RankCircuits.Cash.L.D q81 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q82 q104 q106 q143 _ _ _ _ q79 q110 q140 q144 (@Eq.refl Bool true)
                                       have q147 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                       have q148 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q149 := @RankCircuits.Cash.Proof.aj ℝ q2 q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                                       have q150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q112 (RankCircuits.Cash.Proof.normNeg _ _ _ q147 q148) q149
                                       have q151 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q150 (Stage.cast_N p)
                                       have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q153 := @RankCircuits.Cash.Proof.left1 ℝ _ q81 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q77 RankCircuits.Cash.Proof.z q81 q152 (@RankCircuits.Cash.Proof.azr ℝ q2 q81)
                                       let q154 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q77) 1 RankCircuits.Cash.Proof.eps
                                       have q155 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q154 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q156 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q155 (@RankCircuits.Cash.Proof.azr ℝ q2 q142)
                                       have q157 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q142 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q154))
                                       have q159 := fun (q75 : RankCircuits.Cash.L.D q77 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q82 q78 q153 q156 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q146) q75
                                         (RankCircuits.Cash.L.packD _ _ q151) q157 (@Eq.refl Bool true)
                                       have q161 := fun (q72 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q74 _ _ _ (RankCircuits.Cash.L.refute _ _ q159) (RankCircuits.Cash.L.refute _ _ q159) q72 rfl
                                       have q163 := fun (q69 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q71 _ _ _ (RankCircuits.Cash.L.refute _ _ q161) (RankCircuits.Cash.L.refute _ _ q159) q69 rfl
                                       have q165 := fun (q66 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q68 _ _ _ (RankCircuits.Cash.L.refute _ _ q163) (RankCircuits.Cash.L.refute _ _ q163) q66 rfl
                                       have q167 := fun (q63 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q65 _ _ _ (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q159) q63 rfl
                                       have q169 := fun (q60 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q62 _ _ _ (RankCircuits.Cash.L.refute _ _ q167) (RankCircuits.Cash.L.refute _ _ q167) q60 rfl
                                       have q171 := fun (q57 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q59 _ _ _ (RankCircuits.Cash.L.refute _ _ q169) (RankCircuits.Cash.L.refute _ _ q159) q57 rfl
                                       have q173 := fun (q54 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q56 _ _ _ (RankCircuits.Cash.L.refute _ _ q171) (RankCircuits.Cash.L.refute _ _ q171) q54 rfl
                                       have q175 := fun (q51 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q53 _ _ _ (RankCircuits.Cash.L.refute _ _ q173) (RankCircuits.Cash.L.refute _ _ q159) q51 rfl
                                       have q177 := fun (q48 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q50 _ _ _ (RankCircuits.Cash.L.refute _ _ q175) (RankCircuits.Cash.L.refute _ _ q175) q48 rfl
                                       have q179 := fun (q45 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q47 _ _ _ (RankCircuits.Cash.L.refute _ _ q177) (RankCircuits.Cash.L.refute _ _ q177) q45 rfl
                                       have q181 := fun (q42 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q44 _ _ _ (RankCircuits.Cash.L.refute _ _ q179) (RankCircuits.Cash.L.refute _ _ q159) q42 rfl
                                       have q183 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q181) (RankCircuits.Cash.L.refute _ _ q181) q39 rfl
                                       have q185 := fun (q36 : RankCircuits.Cash.L.D q33 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q183) (RankCircuits.Cash.L.refute _ _ q183) q36 rfl
                                       have q186 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q147) q74
                                       have q187 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q186 q147 q71
                                       have q188 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q187 q68
                                       have q189 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q188 q147 q65
                                       have q190 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q189 q62
                                       have q191 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q190 q147 q59
                                       have q192 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q191 q56
                                       have q193 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q192 q147 q53
                                       have q194 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q193 q50
                                       have q195 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q194 q47
                                       have q196 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q195 q147 q44
                                       have q197 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q196 q41
                                       have q198 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q197 q38
                                       have q199 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q31 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q200 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q199
                                       have q201 := @RankCircuits.Cash.Proof.aj ℝ q2 q33 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q31)
                                       have q202 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q198 q200 q201
                                       have q203 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q202 (Stage.cast_A p)
                                       have q204 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q31 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q205 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q204 (@RankCircuits.Cash.Proof.azr ℝ q2 q33)
                                       let q206 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q32) 1 RankCircuits.Cash.Proof.eps
                                       have q207 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q206 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q208 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q33) 1 RankCircuits.Cash.Proof.eps
                                       let q209 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q208
                                       have q210 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q207 (@RankCircuits.Cash.Proof.azl ℝ q2 q209)
                                       have q211 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q206 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q212 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q208 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q213 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q206
                                       let q214 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q208
                                       have q215 := @RankCircuits.Cash.Proof.both ℝ _ q213 q214 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q206) q209 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q211 q212 q126
                                       have q216 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q213 q214)
                                       have q218 := fun (q30 : RankCircuits.Cash.L.D q32 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q34 q35 q205 q210 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q185) q30
                                         (RankCircuits.Cash.L.packD _ _ q203) (RankCircuits.Cash.L.negD _ _ _ q215 q216) (@Eq.refl Bool true)
                                       have q220 := fun (q28 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q218) (RankCircuits.Cash.L.refute _ _ q218) q28 rfl
                                       have q222 := fun (q26 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q27 _ _ _ (RankCircuits.Cash.L.refute _ _ q220) (RankCircuits.Cash.L.refute _ _ q218) q26 rfl
                                       have q224 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q25 _ _ _ (RankCircuits.Cash.L.refute _ _ q222) (RankCircuits.Cash.L.refute _ _ q222) q24 rfl
                                       have q226 := fun (q22 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q224) (RankCircuits.Cash.L.refute _ _ q218) q22 rfl
                                       have q228 := fun (q20 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q21 _ _ _ (RankCircuits.Cash.L.refute _ _ q226) (RankCircuits.Cash.L.refute _ _ q226) q20 rfl
                                       have q230 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q19 _ _ _ (RankCircuits.Cash.L.refute _ _ q228) (RankCircuits.Cash.L.refute _ _ q218) q18 rfl
                                       have q232 := fun (q16 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q230) (RankCircuits.Cash.L.refute _ _ q230) q16 rfl
                                       have q234 := fun (q14 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q15 _ _ _ (RankCircuits.Cash.L.refute _ _ q232) (RankCircuits.Cash.L.refute _ _ q218) q14 rfl
                                       have q236 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q13 _ _ _ (RankCircuits.Cash.L.refute _ _ q234) (RankCircuits.Cash.L.refute _ _ q234) q12 rfl
                                       have q238 := fun (q10 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q236) (RankCircuits.Cash.L.refute _ _ q236) q10 rfl
                                       have q240 := fun (q8 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ _ _ (RankCircuits.Cash.L.refute _ _ q238) (RankCircuits.Cash.L.refute _ _ q218) q8 rfl
                                       have q242 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q7 _ _ _ (RankCircuits.Cash.L.refute _ _ q240) (RankCircuits.Cash.L.refute _ _ q240) q6 rfl
                                       let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q4 500 RankCircuits.Cash.Proof.eps)
                                       have q245 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q244
                                       let q247 : ℝ := Nat.cast (Stage.K p)
                                       let q248 := RankCircuits.Cash.Proof.pre q247 1 RankCircuits.Cash.Proof.eps
                                       have q249 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q247)
                                       let q251 := q247⁻¹
                                       let q254 := RankCircuits.Cash.Proof.pre q251 1 RankCircuits.Cash.Proof.eps
                                       let q255 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q254
                                       let q257 := RankCircuits.Cash.Proof.pre (zone r) 1 RankCircuits.Cash.Proof.eps
                                       let q258 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q257
                                       have q259 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q258
                                       let q261 := Stage.band p
                                       let q262 := RankCircuits.Cash.Proof.pre (h r) 1 RankCircuits.Cash.Proof.eps
                                       let q263 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q261 1 q262)
                                       have q264 := RankCircuits.Cash.Proof.preL q261 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q262)
                                       have q265 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q264 rfl
                                       let q267 := RankCircuits.Cash.Proof.pre q261 1 RankCircuits.Cash.Proof.eps
                                       let q268 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q267
                                       have q269 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q268
                                       have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q271 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q270 (@RankCircuits.Cash.Proof.azl ℝ q2 q268)
                                       have q272 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1⟩) rfl
                                       have q273 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) q3 rfl
                                       have q274 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q272 q273 (RankCircuits.Cash.L.packD _ _ q109)
                                       have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q267 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q276 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q275 q126
                                       have q277 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q267 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q278 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q277 q126
                                       have q279 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                       have q280 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q3 rfl
                                       have q281 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q280
                                       have q282 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) q281 q273
                                       have q283 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 2) q282
                                       have q284 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q285 := @RankCircuits.Cash.Proof.ajs ℝ q2 q268 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps)
                                       have q286 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q261) (RankCircuits.Cash.Proof.normNeg _ _ _ q283 q284) q285
                                       have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q286 (And.left (Stage.band_rule p))
                                       have q288 := RankCircuits.Cash.L.negD _ _ 5 q278 (RankCircuits.Cash.L.packD _ _ q287)
                                       have q289 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) q3 rfl
                                       have q290 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q267) rfl
                                       have q291 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q267)
                                       have q292 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q290 q291
                                       have q293 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q85 q292 q288
                                       have q294 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) q3 rfl
                                       have q295 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q267) rfl
                                       have q296 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q268
                                       have q297 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q295 q296
                                       have q298 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q272 q297 (RankCircuits.Cash.L.negD _ _ _ q276 q293)
                                       have q299 := @RankCircuits.Cash.L.linkOne ℝ q2 RankCircuits.Cash.L.Rules.realLaw
                                       have q300 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q301 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q299 q83 q272 q85 q289 q300
                                       have q302 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q303 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q268) 1 RankCircuits.Cash.Proof.eps)
                                       have q304 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q302 (@RankCircuits.Cash.Proof.azl ℝ q2 q303)
                                       have q305 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                         ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) q303)
                                       have q307 := fun (q266 : RankCircuits.Cash.L.D q268 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q269 q301 q271 q304 _ _ _ _ q266 q274 q298 q305 (@Eq.refl Bool true)
                                       let q309 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q262
                                       have q310 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q309
                                       have q311 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q270 (@RankCircuits.Cash.Proof.azl ℝ q2 q309)
                                       have q312 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q262 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                       have q313 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q312 q126
                                       have q314 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q262 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q315 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q314 q126
                                       have q316 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q309 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                         (RankCircuits.Cash.Proof.normNeg _ _ _ q283 q284) (@RankCircuits.Cash.Proof.ajs ℝ _ q309 _)) (And.left (@h_rule p r))
                                       have q317 := RankCircuits.Cash.L.negD _ _ 5 q315 (RankCircuits.Cash.L.packD _ _ q316)
                                       have q318 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q262) rfl
                                       have q319 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q262)
                                       have q320 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q289 q318 q319
                                       have q321 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q85 q320 q317
                                       have q322 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q262) rfl
                                       have q323 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 1⟩ RankCircuits.Cash.Proof.eps) q309
                                       have q324 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q294 q322 q323
                                       have q325 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q272 q324 (RankCircuits.Cash.L.negD _ _ _ q313 q321)
                                       have q327 := fun (q308 : RankCircuits.Cash.L.D q309 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q310 q301 q311 (@RankCircuits.Cash.Proof.left0 ℝ _ _ _ _ _ _ q302
                                         (@RankCircuits.Cash.Proof.azl ℝ _ _)) _ _ _ _ q308 q274 q325 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                       have q329 := fun (q260 : RankCircuits.Cash.L.D q263 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q265 _ _ _ (RankCircuits.Cash.L.refute _ _ q307) (RankCircuits.Cash.L.refute _ _ q327) q260 rfl
                                       have q330 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q261) (@RankCircuits.Cash.Proof.normAtom ℝ q2 (h r)) q265
                                       have q331 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q332 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) q331
                                       have q333 := @RankCircuits.Cash.Proof.aj ℝ q2 q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257)
                                       have q334 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q330 q332 q333
                                       have q335 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q334 (@zone_eq p r)
                                       have q336 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q263
                                       have q337 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q338 := @RankCircuits.Cash.Proof.left1 ℝ _ q263 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q257) q258 RankCircuits.Cash.Proof.z q263 q337 (@RankCircuits.Cash.Proof.azr ℝ q2 q263)
                                       let q339 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q258) 1 RankCircuits.Cash.Proof.eps
                                       have q340 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q339 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q341 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q263) 1 RankCircuits.Cash.Proof.eps
                                       let q342 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q341
                                       have q343 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q340 (@RankCircuits.Cash.Proof.azl ℝ q2 q342)
                                       have q344 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q339 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q345 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q341 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q346 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q339
                                       let q347 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q341
                                       have q348 := @RankCircuits.Cash.Proof.both ℝ _ q346 q347 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q339) q342 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q344 q345 q126
                                       have q349 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q346 q347)
                                       have q351 := fun (q256 : RankCircuits.Cash.L.D q258 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q336 q259 q338 q343 _ _ 4 7 (RankCircuits.Cash.L.refute _ _ q329) q256
                                         (RankCircuits.Cash.L.packD _ _ q335) (RankCircuits.Cash.L.negD _ _ _ q348 q349) (@Eq.refl Bool true)
                                       let q353 := RankCircuits.Cash.Proof.pre (zone r) 1 q254
                                       let q354 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q353
                                       have q355 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q354
                                       let q356 := RankCircuits.Cash.Proof.pre (row r) 1 RankCircuits.Cash.Proof.eps
                                       let q357 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q356
                                       have q358 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q357
                                       have q359 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q356 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q360 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q356
                                       have q361 := @RankCircuits.Cash.Proof.left0 ℝ _ q360 q354 q357 RankCircuits.Cash.Proof.z q354 q359 (@RankCircuits.Cash.Proof.azl ℝ q2 q354)
                                       let q364 := 1 + t r
                                       let q365 := q364⁻¹
                                       let q366 := RankCircuits.Cash.Proof.pre q365 1 RankCircuits.Cash.Proof.eps
                                       have q367 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q364)
                                       have q373 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q374 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q133 q373 q126
                                       have q375 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normOne ℝ q2) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) q374
                                       have q376 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩
                                         (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps)))
                                       have q377 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q375 q376
                                       let q380 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 RankCircuits.Cash.Proof.eps)
                                       have q381 := @RankCircuits.Cash.Proof.ajs ℝ q2 q380 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                       have q383 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q380
                                       have q384 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 98)
                                       let q385 : ℝ := Nat.cast (Stage.e p).d
                                       let q386 := 100 * q385
                                       let q387 := q386⁻¹
                                       let q388 := RankCircuits.Cash.Proof.pre q385 1 RankCircuits.Cash.Proof.eps
                                       have q389 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨100, 0, 0⟩) (⟨1, 0, 0⟩) (⟨100, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q388) rfl
                                       have q390 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 100) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q385) q389
                                       have q391 := RankCircuits.Cash.Proof.invOther _ _ _ _ q390 q390 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q387)
                                       have q392 := RankCircuits.Cash.L.linkGiven _ _ _ q391 (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                       let q394 := RankCircuits.Cash.Proof.pre q387 1 RankCircuits.Cash.Proof.eps
                                       let q395 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q394
                                       have q396 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q386)
                                       have q398 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q126
                                       have q399 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q387) q398 (@RankCircuits.Cash.Proof.azr ℝ q2 q395)
                                       have q404 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q388 (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) rfl
                                       have q405 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 100, 0⟩ q388)
                                       have q406 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q390 q404) q405
                                       have q408 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨100, 0, 0⟩) rfl
                                       have q409 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100, 0, 0⟩) (⟨0, 100, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q388) rfl
                                       have q410 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q411 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 ((Stage.e p).d)
                                       have q412 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q385 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q385) q398
                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) q411
                                       have q413 := RankCircuits.Cash.L.negD _ _ 5 q410 (RankCircuits.Cash.L.packD _ _ q412)
                                       have q414 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q408 q409 q413
                                       have q416 := fun (q403 : q386 < 0) => have q407 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q406 q403 :); have q415 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q407) q414 :); (RankCircuits.Cash.L.botD _ q415 :)
                                       have q417 := fun (q393 : RankCircuits.Cash.L.D q395 2) => have q402 := (fun (q397 : 0 ≤ q387) => have q400 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q399 q397 :);
                                         have q401 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q400) q393 :); (RankCircuits.Cash.L.botD _ q401 :) :); (Or.elim q396 q402 q416 :)
                                       have q418 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q2 q394) (@Eq.refl Bool true)
                                       have q419 := @RankCircuits.Cash.Proof.normMul ℝ _ 1 q387 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q395 q395 (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q2 q387) q418
                                       have q420 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 1 q386) q419
                                       have q421 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q394 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q422 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q394
                                       have q423 := @RankCircuits.Cash.Proof.normNeg ℝ _ (1 / q386) q395 q422 q420 q421
                                       have q424 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (t r)) q423 (@RankCircuits.Cash.Proof.aj ℝ q2 q380 q422)
                                       have q425 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q424 (And.left (@t_rule p r))
                                       have q426 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q394 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q427 := @RankCircuits.Cash.Proof.left1 ℝ _ q380 q422 q395 RankCircuits.Cash.Proof.z q380 q426 (@RankCircuits.Cash.Proof.azr ℝ q2 q380)
                                       let q428 := RankCircuits.Cash.Proof.pre (Real.log q386⁻¹) 1 RankCircuits.Cash.Proof.eps
                                       have q429 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q428 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q430 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q380) 1 RankCircuits.Cash.Proof.eps)
                                       have q431 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.azr ℝ q2 q430)
                                       let q432 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q428
                                       have q433 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q430 q432)
                                       have q435 := fun (q382 : RankCircuits.Cash.L.D q380 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q383 q392 q427 q431 _ _ 5 _ q382 (RankCircuits.Cash.L.refute _ _ q417)
                                         (RankCircuits.Cash.L.packD _ _ q425) q433 (@Eq.refl Bool true)
                                       have q437 := fun (q379 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) q380) 6) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ (@RankCircuits.Cash.L.linkGiven ℝ _ _ q364 _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ q380 _ (@RankCircuits.Cash.Proof.normOne ℝ q2)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.aj ℝ _ _ q380)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _)) q299 q381 (@RankCircuits.Cash.Proof.azr ℝ _ _) _ 1 _ _ q379
                                         (RankCircuits.Cash.L.packD _ _ q109) (RankCircuits.Cash.L.refute _ _ q435) (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                       have q438 := RankCircuits.Cash.L.negD _ _ _ q374 (RankCircuits.Cash.L.refute _ _ q437)
                                       have q440 := fun (q372 : q364 ≤ 0) => have q378 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q377 q372 :); have q439 := (RankCircuits.Cash.L.intersect _ 5 2
                                         (RankCircuits.Cash.L.packD _ _ q378) q438 :); (RankCircuits.Cash.L.botD _ q439 :)
                                       have q441 := fun (q363 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q366) 6) => have q371 := (fun (q368 : 0 < q365) =>
                                         have q369 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q365 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q365)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q126) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q368 :); have q370 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q369) q363 :); (RankCircuits.Cash.L.botD _ q370 :) :); (Or.elim (And.left (And.right q367)) q371 q440 :)
                                       let q443 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (row r) 1 q366)
                                       have q444 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q443
                                       let q445 := RankCircuits.Cash.Proof.pre (side r) 1 RankCircuits.Cash.Proof.eps
                                       let q446 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q445
                                       have q447 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q446
                                       have q448 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q445 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q449 := @RankCircuits.Cash.Proof.left1 ℝ _ q443 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q445) q446 RankCircuits.Cash.Proof.z q443 q448 (@RankCircuits.Cash.Proof.azr ℝ q2 q443)
                                       have q451 := RankCircuits.Cash.Proof.preL (t r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q445)
                                       have q452 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q451 rfl
                                       have q455 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 q386)
                                       let q462 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 200 RankCircuits.Cash.Proof.eps)
                                       have q463 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q462
                                       have q465 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 100 100 q3
                                       have q466 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q465 rfl
                                       have q468 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 50 50 q3
                                       have q469 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
                                       have q471 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 25 25 q3
                                       have q472 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q471 rfl
                                       have q474 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 24 1 q3
                                       have q475 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q474 rfl
                                       have q477 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 12 12 q3
                                       have q478 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q477 rfl
                                       have q480 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 6 q3
                                       have q481 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q480 rfl
                                       have q483 := fun (q479 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 12 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q481 _ _ _ (RankCircuits.Cash.L.refute _ _ q165) (RankCircuits.Cash.L.refute _ _ q165) q479 rfl
                                       have q485 := fun (q476 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 24 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q478 _ _ _ (RankCircuits.Cash.L.refute _ _ q483) (RankCircuits.Cash.L.refute _ _ q483) q476 rfl
                                       have q487 := fun (q473 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 25 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q475 _ _ _ (RankCircuits.Cash.L.refute _ _ q485) (RankCircuits.Cash.L.refute _ _ q159) q473 rfl
                                       have q489 := fun (q470 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 50 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q472 _ _ _ (RankCircuits.Cash.L.refute _ _ q487) (RankCircuits.Cash.L.refute _ _ q487) q470 rfl
                                       have q491 := fun (q467 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 100 RankCircuits.Cash.Proof.eps)) 6) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q469 _ _ _ (RankCircuits.Cash.L.refute _ _ q489) (RankCircuits.Cash.L.refute _ _ q489) q467 rfl
                                       have q493 := fun (q464 : RankCircuits.Cash.L.D q462 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q466 _ _ _ (RankCircuits.Cash.L.refute _ _ q491) (RankCircuits.Cash.L.refute _ _ q491) q464 rfl
                                       have q494 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q188 q481
                                       have q495 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q494 q478
                                       have q496 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q495 q147 q475
                                       have q497 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q496 q472
                                       have q498 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q497 q469
                                       have q499 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q498 q466
                                       have q500 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q499 (@RankCircuits.Cash.Proof.normNeg ℝ _ q385 _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q385) q410) (@RankCircuits.Cash.Proof.aj ℝ _ q462 _)
                                       have q501 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q500 (Stage.cast_d p)
                                       have q502 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q385)
                                       have q503 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q385) q502
                                       have q504 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q505 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q504 (@RankCircuits.Cash.Proof.azr ℝ q2 q462)
                                       let q506 := RankCircuits.Cash.Proof.pre (Real.log q385) 1 RankCircuits.Cash.Proof.eps
                                       have q507 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q506 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q508 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q462) 1 RankCircuits.Cash.Proof.eps
                                       let q509 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q508
                                       have q510 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q507 (@RankCircuits.Cash.Proof.azl ℝ q2 q509)
                                       have q511 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q506 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q512 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q508 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q513 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q506
                                       let q514 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q508
                                       have q515 := @RankCircuits.Cash.Proof.both ℝ _ q513 q514 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q506) q509 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q511 q512 q126
                                       have q516 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q513 q514)
                                       have q518 := fun (q461 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q388) 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q463 q503 q505 q510 _ _ 4 7
                                         (RankCircuits.Cash.L.refute _ _ q493) q461 (RankCircuits.Cash.L.packD _ _ q501) (RankCircuits.Cash.L.negD _ _ _ q515 q516) (@Eq.refl Bool true)
                                       have q519 := RankCircuits.Cash.L.negD _ _ _ q410 (RankCircuits.Cash.L.refute _ _ q518)
                                       have q520 := RankCircuits.Cash.L.posScaleD _ _ _ 2 q408 q409 q519
                                       have q523 := fun (q460 : q386 ≤ 0) => have q521 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q406 q460 :); have q522 := (RankCircuits.Cash.L.intersect _ 5 _
                                         (RankCircuits.Cash.L.packD _ _ q521) q520 :); (RankCircuits.Cash.L.botD _ q522 :)
                                       have q524 := fun (q454 : RankCircuits.Cash.L.D q395 6) => have q459 := (fun (q456 : 0 < q387) => have q457 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q399 q456 :);
                                         have q458 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q457) q454 :); (RankCircuits.Cash.L.botD _ q458 :) :); (Or.elim (And.left (And.right q455)) q459 q523 :)
                                       have q526 := fun (q453 : RankCircuits.Cash.L.D q380 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q383 q392 q427 q431 _ _ 5 _ q453 (RankCircuits.Cash.L.refute _ _ q524)
                                         (RankCircuits.Cash.L.packD _ _ q425) q433 rfl
                                       let q528 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (t r) 1 q445)
                                       have q529 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q528
                                       let q530 := RankCircuits.Cash.Proof.pre (span r) 1 RankCircuits.Cash.Proof.eps
                                       have q531 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q530 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q532 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q530
                                       have q533 := @RankCircuits.Cash.Proof.left1 ℝ _ q528 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q530) q532 RankCircuits.Cash.Proof.z q528 q531 (@RankCircuits.Cash.Proof.azr ℝ q2 q528)
                                       have q535 := And.right (@RankCircuits.Cash.Rules.inv_rule ℝ q2 (span r))
                                       have q537 := @RankCircuits.Cash.Proof.normAtom ℝ q2 ((span r)⁻¹)
                                       let q538 := RankCircuits.Cash.Proof.pre (span r)⁻¹ 1 RankCircuits.Cash.Proof.eps
                                       have q539 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q538 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q540 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q538)
                                       have q541 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q537 q539) q540
                                       have q544 := RankCircuits.Cash.Proof.preL (u r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q538)
                                       have q545 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL q261 _ _ _ 1 q544) (@Eq.refl Bool true)
                                       let q547 := RankCircuits.Cash.Proof.pre (u r) 1 RankCircuits.Cash.Proof.eps
                                       have q548 := RankCircuits.Cash.Proof.preL q261 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q547)
                                       have q549 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q548 rfl
                                       let q551 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q547
                                       have q552 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q551
                                       have q553 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q426 (@RankCircuits.Cash.Proof.azl ℝ q2 q551)
                                       have q554 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q547 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q555 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q421 q554 q126
                                       have q556 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q547 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q557 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q426 q556 q126
                                       have q558 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q551 q422 _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q423
                                         (@RankCircuits.Cash.Proof.ajs ℝ _ q551 q422)) (And.left (@u_rule p r))
                                       have q559 := @RankCircuits.Cash.L.negD ℝ _ (RankCircuits.Cash.Proof.node q422 q551) (RankCircuits.Cash.Proof.node q395 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q547)) 5 q557
                                         (RankCircuits.Cash.L.packD _ _ q558)
                                       have q560 := @RankCircuits.Cash.L.negD ℝ _ (RankCircuits.Cash.Proof.node q395 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q547)) (RankCircuits.Cash.Proof.node q422 q551) 6 q555 q559
                                       let q561 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q551) 1 RankCircuits.Cash.Proof.eps
                                       let q562 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q561
                                       have q563 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q429 (@RankCircuits.Cash.Proof.azl ℝ q2 q562)
                                       have q564 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q428 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q565 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q561 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q566 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q428
                                       let q567 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q561
                                       have q568 := @RankCircuits.Cash.Proof.both ℝ _ q566 q567 q432 q562 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q564 q565 q126
                                       have q569 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q566 q567)
                                       have q571 := fun (q550 : RankCircuits.Cash.L.D q551 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q552 q392 q553 q563 _ _ 5 7 q550 (RankCircuits.Cash.L.refute _ _ q524) q560
                                         (RankCircuits.Cash.L.negD _ _ _ q568 q569) (@Eq.refl Bool true)
                                       have q573 := fun (q546 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre q261 1 q547)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q549 _ _ _
                                         (RankCircuits.Cash.L.refute _ _ q307) (RankCircuits.Cash.L.refute _ _ q571) q546 rfl
                                       let q575 := RankCircuits.Cash.Proof.pre q261 1 (RankCircuits.Cash.Proof.pre (u r) 1 q538)
                                       let q576 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q575
                                       have q577 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q576
                                       let q578 := RankCircuits.Cash.Proof.pre (target r) 1 RankCircuits.Cash.Proof.eps
                                       let q579 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q578
                                       have q580 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q579
                                       have q581 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q578 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q582 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q578
                                       have q583 := @RankCircuits.Cash.Proof.left0 ℝ _ q582 q576 q579 RankCircuits.Cash.Proof.z q576 q581 (@RankCircuits.Cash.Proof.azl ℝ q2 q576)
                                       let q585 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 1⟩ q578
                                       have q586 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q585
                                       have q587 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 1⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q578) rfl
                                       let q589 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (T r)) 1 RankCircuits.Cash.Proof.eps
                                       have q590 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q589 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q591 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (T r))
                                       have q592 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q589 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q593 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q589)
                                       have q594 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q591 q592) q593
                                       have q597 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (target r) 2
                                       have q598 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (target r)
                                       have q599 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q598 q281 q587
                                       have q600 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q578 (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) rfl
                                       have q601 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q597 q599) q600
                                       have q602 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q591 q601 (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
                                       have q603 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q602 (And.left (@T_rule p r))
                                       have q604 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q578 (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
                                       have q605 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q604 q592 q126
                                       have q606 := RankCircuits.Cash.L.negD _ _ 5 q605 (RankCircuits.Cash.L.packD _ _ q603)
                                       have q607 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1⟩) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q578) rfl
                                       have q608 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q589) rfl
                                       have q609 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q607 q608 (@RankCircuits.Cash.Proof.aj ℝ _ q579 _)
                                       have q610 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q85 q609 q606
                                       have q611 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q589) rfl
                                       have q612 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q587 q611 (@RankCircuits.Cash.Proof.aj ℝ _ q585 _)
                                       have q613 := RankCircuits.Cash.L.posScaleD _ _ _ _ q272 q612 q610
                                       have q614 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q589)
                                       have q615 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q590 (@RankCircuits.Cash.Proof.azr ℝ q2 q585)
                                       let q616 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q589)) 1 RankCircuits.Cash.Proof.eps
                                       have q617 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q616 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q618 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q585) 1 RankCircuits.Cash.Proof.eps)
                                       have q619 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q617 (@RankCircuits.Cash.Proof.azr ℝ q2 q618)
                                       have q620 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q618 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q616))
                                       have q624 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q579 _ _ q598 (RankCircuits.Cash.Proof.normNeg _ _ _ q591 q592)
                                         (@RankCircuits.Cash.Proof.aj ℝ _ q579 _)) (And.right (@T_rule p r))
                                       have q628 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (q261 * u r) (span r)
                                       have q629 := Eq.trans q628 (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ _ _ q576 (@RankCircuits.Cash.Proof.normMul ℝ _ q261 _ q268 q551 _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q261)
                                         (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q549) q537 q545)
                                       have q630 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q578 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q631 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q629 (RankCircuits.Cash.Proof.normNeg _ _ _ q598 q630) (@RankCircuits.Cash.Proof.ajs ℝ q2 q576 q582)
                                       have q632 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q631 (@target_eq p r)
                                       have q633 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q575 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q634 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q575
                                       have q635 := @RankCircuits.Cash.Proof.both ℝ _ q582 q576 q579 q634 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q581 q633 q126
                                       have q636 := RankCircuits.Cash.L.negD _ _ 4 q635 (RankCircuits.Cash.L.packD _ _ q632)
                                       have q637 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q575 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q638 := @RankCircuits.Cash.Proof.both ℝ _ q579 q634 q582 q576 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q630 q637 q126
                                       let q639 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q579) 1 RankCircuits.Cash.Proof.eps
                                       have q640 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q639 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q641 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q576) 1 RankCircuits.Cash.Proof.eps)
                                       have q642 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q640 (@RankCircuits.Cash.Proof.azr ℝ q2 q641)
                                       have q643 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q641 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q639))
                                       have q652 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q398 (@RankCircuits.Cash.Proof.azr ℝ q2 q532)
                                       have q664 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q530 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q665 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q664
                                       have q666 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q530)
                                       have q667 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q665 q666
                                       have q673 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q528 _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q380 q446 q528
                                         (@RankCircuits.Cash.Proof.normAtom ℝ q2 (t r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q452) q665 (@RankCircuits.Cash.Proof.aj ℝ _ q528 _)) (@span_eq p r)
                                       have q674 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log (span r))
                                       have q675 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (span r)) q674
                                       have q676 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (Real.log (span r)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q677 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q528) 1 RankCircuits.Cash.Proof.eps)
                                       have q678 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q676 (@RankCircuits.Cash.Proof.azr ℝ q2 q677)
                                       have q679 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q677 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log (span r)) 1 RankCircuits.Cash.Proof.eps)))
                                       have q684 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (row r) q364
                                       have q685 := @RankCircuits.Cash.Proof.preL ℝ _ (row r) RankCircuits.Cash.Proof.eps q366 q366 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q366)
                                       have q686 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q685 (@Eq.refl Bool true)
                                       have q687 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q365) q686
                                       have q688 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q445 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q689 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (side r)) q688
                                       have q690 := @RankCircuits.Cash.Proof.aj ℝ q2 q443 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q445)
                                       have q691 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q684 q687) q689 q690
                                       have q692 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q691 (@side_eq p r)
                                       let q693 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q446) 1 RankCircuits.Cash.Proof.eps
                                       have q694 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q693 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q695 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q443) 1 RankCircuits.Cash.Proof.eps)
                                       have q696 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q694 (@RankCircuits.Cash.Proof.azr ℝ q2 q695)
                                       have q697 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q695 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q693))
                                       have q702 := @RankCircuits.Cash.Rules.div_rule ℝ q2 (zone r) q247
                                       have q703 := RankCircuits.Cash.Proof.preL (zone r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q254)
                                       have q704 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q703 rfl
                                       have q705 := @RankCircuits.Cash.Proof.normMul ℝ _ (zone r) q251 q258 q255 q354 (@RankCircuits.Cash.Proof.normAtom ℝ q2 (zone r)) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q251) q704
                                       have q706 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q356 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q707 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (row r)) q706
                                       have q708 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q702 q705) q707 (@RankCircuits.Cash.Proof.ajs ℝ q2 q354 q360)
                                       have q709 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q708 (@row_eq p r)
                                       have q710 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q353 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       let q711 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q353
                                       have q712 := @RankCircuits.Cash.Proof.both ℝ _ q360 q354 q357 q711 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q359 q710 q126
                                       have q713 := RankCircuits.Cash.L.negD _ _ 4 q712 (RankCircuits.Cash.L.packD _ _ q709)
                                       have q714 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q353 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q715 := @RankCircuits.Cash.Proof.both ℝ _ q357 q711 q360 q354 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q706 q714 q126
                                       let q716 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q357) 1 RankCircuits.Cash.Proof.eps
                                       have q717 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q716 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q718 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q354) 1 RankCircuits.Cash.Proof.eps
                                       let q719 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q718
                                       have q720 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q717 (@RankCircuits.Cash.Proof.azl ℝ q2 q719)
                                       have q721 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q716 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q722 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q718 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q723 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q716
                                       let q724 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q718
                                       have q725 := @RankCircuits.Cash.Proof.both ℝ _ q723 q724 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q716) q719 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q721 q722 q126
                                       have q726 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q723 q724)
                                       have q735 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q736 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q247) q735
                                       have q737 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248)
                                       have q738 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q736 q737
                                       have q743 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.K p)
                                       have q744 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q247 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q247) q398
                                         (@RankCircuits.Cash.Proof.azr ℝ _ _)) q743
                                       have q746 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (@RankCircuits.Cash.Proof.powSucc ℝ _ q4 2 _ q32 _ (@RankCircuits.Cash.Proof.powDouble ℝ _ q4 1 q32 _
                                         (@RankCircuits.Cash.Proof.normPowOne ℝ _ q4 q32 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4)) q29) (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q27) q25
                                       have q747 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q746 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q23
                                       have q748 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q747 q21
                                       have q749 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q748 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q19
                                       have q750 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q749 q17
                                       have q751 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q750 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q15
                                       have q752 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q751 q13
                                       have q753 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q752 q11
                                       have q754 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q753 (@RankCircuits.Cash.Proof.normAtom ℝ q2 q4) q9
                                       have q755 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q754 q7
                                       have q756 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q755 q5
                                       have q757 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q756 q736 (@RankCircuits.Cash.Proof.aj ℝ _ q244 _)
                                       have q758 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q757 (Stage.cast_K p)
                                       have q759 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Real.log q247)
                                       have q760 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 q247) q759
                                       have q761 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       have q762 := @RankCircuits.Cash.Proof.left1 ℝ _ q244 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q248) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q248) RankCircuits.Cash.Proof.z q244 q761
                                         (@RankCircuits.Cash.Proof.azr ℝ q2 q244)
                                       let q763 := RankCircuits.Cash.Proof.pre (Real.log q247) 1 RankCircuits.Cash.Proof.eps
                                       have q764 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q763 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q765 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q244) 1 RankCircuits.Cash.Proof.eps
                                       let q766 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q765
                                       have q767 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q764 (@RankCircuits.Cash.Proof.azl ℝ q2 q766)
                                       have q768 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q763 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                       have q769 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q765 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                       let q770 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q763
                                       let q771 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q765
                                       have q772 := @RankCircuits.Cash.Proof.both ℝ _ q770 q771 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q763) q766 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q768 q769 q126
                                       have q773 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q770 q771)
                                       have q777 := fun (q1 : @Not (@Ne ℝ (Nat.cast (T r)) 0)) => have q595 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q594 (Classical.byContradiction q1) :);
                                         have q596 := (RankCircuits.Cash.L.negD _ _ 4 q590 (RankCircuits.Cash.L.packD _ _ q595) :); have q622 := (fun (q584 : RankCircuits.Cash.L.D q579 1) =>
                                         have q588 := (RankCircuits.Cash.L.posScaleD _ _ _ _ q272 q587 q584 :); (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q586 q614 q615 q619 _ 4 _ _ q588 q596 q613 q620 (@Eq.refl Bool true) :) :);
                                         have q626 := (fun (q623 : RankCircuits.Cash.L.D q579 2) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q580 q614 (@RankCircuits.Cash.Proof.left1 ℝ _ q579 _ _ _ q579 q590
                                         (@RankCircuits.Cash.Proof.azr ℝ _ q579)) (@RankCircuits.Cash.Proof.left1 ℝ _ _ _ _ _ _ q617 (@RankCircuits.Cash.Proof.azr ℝ _ _)) _ 4 5 _ q623 q596 (RankCircuits.Cash.L.packD _ _ q624)
                                         (@RankCircuits.Cash.L.topD ℝ _ _) rfl :); have q627 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q622) (RankCircuits.Cash.L.refute _ _ q626) :); have q645 := (fun
                                         (q574 : RankCircuits.Cash.L.D q576 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q577 q580 q583 q642 _ _ 4 _ q574 q627 (RankCircuits.Cash.L.negD _ _ 4 q638 q636) q643
                                         (@Eq.refl Bool true) :); have q647 := (fun (q543 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538) 3) => RankCircuits.Cash.L.Product.conflict _ _ _ q545 _ _ _
                                         (RankCircuits.Cash.L.refute _ _ q573) q543 (RankCircuits.Cash.L.refute _ _ q645) rfl :); have q648 := (@RankCircuits.Cash.L.weaken ℝ _ (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q538) 4 5 rfl
                                         (RankCircuits.Cash.L.refute _ _ q647) :); have q650 := (fun (q536 : (span r)⁻¹ < 0) => have q542 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q541 q536 :);
                                         have q649 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q542) (RankCircuits.Cash.L.negD _ _ _ q539 q648) :); (RankCircuits.Cash.L.botD _ q649 :) :); have q657 := (fun
                                         (q534 : RankCircuits.Cash.L.D q532 2) => have q655 := (fun (q651 : 0 ≤ span r) => have q653 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q652 q651 :);
                                         have q654 := (RankCircuits.Cash.L.intersect _ 5 _ (RankCircuits.Cash.L.packD _ _ q653) q534 :); (RankCircuits.Cash.L.botD _ q654 :) :); (Or.elim (And.left (And.right
                                         (And.right q535))) q650 q655 :) :); have q662 := (fun (q659 : 0 < (span r)⁻¹) => have q660 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _
                                         (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ q537 q398 (@RankCircuits.Cash.Proof.azr ℝ _ _)) q659 :); have q661 := (RankCircuits.Cash.L.intersect _ 1 _ (RankCircuits.Cash.L.packD _ _ q660)
                                         (@RankCircuits.Cash.L.weaken ℝ _ _ 4 6 (@Eq.refl Bool true) (RankCircuits.Cash.L.refute _ _ q647)) :); (RankCircuits.Cash.L.botD _ q661 :) :); have q671 := (fun
                                         (q658 : RankCircuits.Cash.L.D q532 1) => have q670 := (fun (q663 : span r ≤ 0) => have q668 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q667 q663 :);
                                         have q669 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q668) (RankCircuits.Cash.L.negD _ _ _ q664 q658) :); (RankCircuits.Cash.L.botD _ q669 :) :); (Or.elim (And.left
                                         (And.right q535)) q662 q670 :) :); have q672 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q657) (RankCircuits.Cash.L.refute _ _ q671) :); have q681 := (fun
                                         (q527 : RankCircuits.Cash.L.D q528 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q529 q675 q533 q678 _ _ 4 _ q527 q672 (RankCircuits.Cash.L.packD _ _ q673) q679 (@Eq.refl Bool true) :);
                                         have q683 := (fun (q450 : RankCircuits.Cash.L.D q446 3) => RankCircuits.Cash.L.Product.conflict _ _ _ q452 _ _ _ (RankCircuits.Cash.L.refute _ _ q526) q450
                                         (RankCircuits.Cash.L.refute _ _ q681) rfl :); have q699 := (fun (q442 : RankCircuits.Cash.L.D q443 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q444 q447 q449 q696 _ _ 4 _ q442
                                         (RankCircuits.Cash.L.refute _ _ q683) (RankCircuits.Cash.L.packD _ _ q692) q697 (@Eq.refl Bool true) :); have q701 := (fun (q362 : RankCircuits.Cash.L.D q357 3) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q686 _ _ _ q362 (RankCircuits.Cash.L.refute _ _ q441) (RankCircuits.Cash.L.refute _ _ q699) (@Eq.refl Bool true) :); have q728 := (fun
                                         (q352 : RankCircuits.Cash.L.D q354 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q355 q358 q361 q720 _ _ 4 7 q352 (RankCircuits.Cash.L.refute _ _ q701)
                                         (RankCircuits.Cash.L.negD _ _ 4 q715 q713) (RankCircuits.Cash.L.negD _ _ _ q725 q726) (@Eq.refl Bool true) :); have q730 := (fun (q253 : RankCircuits.Cash.L.D q255 3) =>
                                         RankCircuits.Cash.L.Product.conflict _ _ _ q704 _ _ _ (RankCircuits.Cash.L.refute _ _ q351) q253 (RankCircuits.Cash.L.refute _ _ q728) (@Eq.refl Bool true) :);
                                         have q731 := (@RankCircuits.Cash.L.weaken ℝ _ q255 4 6 rfl (RankCircuits.Cash.L.refute _ _ q730) :); have q733 := (fun (q250 : 0 < q251) =>
                                         have q252 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q251 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ q251)
                                         (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q126) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q250 :); have q732 := (RankCircuits.Cash.L.intersect _ 1 _
                                         (RankCircuits.Cash.L.packD _ _ q252) q731 :); (RankCircuits.Cash.L.botD _ q732 :) :); have q742 := (fun (q246 : RankCircuits.Cash.L.D
                                         (RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 : RankCircuits.Cash.Proof.Q } q248) (nat_lit 1)) => have q741 := (fun (q734 : q247 ≤ 0) =>
                                         have q739 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q738 q734 :); have q740 := (RankCircuits.Cash.L.intersect _ 5 2 (RankCircuits.Cash.L.packD _ _ q739)
                                         (@RankCircuits.Cash.L.negD ℝ _ _ _ 1 q735 q246) :); (RankCircuits.Cash.L.botD _ q740 :) :); (Or.elim (And.left (And.right q249)) q733 q741 :) :); have q745 := (RankCircuits.Cash.L.intersect _ _ 5
                                         (RankCircuits.Cash.L.refute _ _ q742) (RankCircuits.Cash.L.packD _ _ q744) :); have q775 := (fun (q243 : RankCircuits.Cash.L.D q244 3) =>
                                         RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q245 q760 q762 q767 _ _ 4 7 q243 q745 (RankCircuits.Cash.L.packD _ _ q758) (RankCircuits.Cash.L.negD _ _ _ q772 q773) (@Eq.refl Bool true) :);
                                         (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q242) (RankCircuits.Cash.L.refute _ _ q242) (RankCircuits.Cash.L.refute _ _ q775) rfl :)
                                       exact Classical.byContradiction q777)]
  have b : r.stamp i s k < r.T := by
    rw [stamp, Nat.floor_lt (by (set_option backward.isDefEq.respectTransparency false in
                                 let q2 : ℝ := Nat.cast (ticket r i s k)
                                 let q3 := divby r i
                                 let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                 let q6 := RankCircuits.Cash.Proof.pre (rate r) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps)
                                 let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                                 have q8 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps)
                                 have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 q8) rfl
                                 let q11 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                                 let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                                 have q13 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q12
                                 have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q16 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                                 have q17 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl
                                 have q18 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                                 have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q18 rfl
                                 have q20 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                 have q21 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                                 have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
                                 have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q24 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q20 q20 q21 q21 q22 q23
                                 have q25 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q26 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q24 q15 q16 q17 q19 q25
                                 have q27 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨11, 0, 19⟩) rfl
                                 have q28 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl
                                 have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q18 rfl
                                 have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                 have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q32 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q33 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                   ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                 have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q32) q33
                                 have q35 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q14 q26 q27 q28 q29 q34
                                 have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                                 have q37 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.azl ℝ q5 q12)
                                 have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q18 rfl
                                 have q39 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                                 have q40 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q27 q38 (RankCircuits.Cash.L.packD _ _ q39)
                                 have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                                 have q43 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                                 have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q42 q43
                                 have q45 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨20, 0, 10⟩) rfl
                                 have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q46 q43
                                 have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                                 have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                 have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q51 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 20) q50
                                 have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q18 rfl
                                 have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 11) q51 q52
                                 have q54 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 11 20) q53
                                 have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                                 have q56 := @RankCircuits.Cash.Proof.ajs ℝ q5 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                                 have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q55) q56
                                 have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 (And.left (@rate_rule p r))
                                 have q59 := RankCircuits.Cash.L.negD _ _ 5 q47 (RankCircuits.Cash.L.packD _ _ q58)
                                 have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q18 rfl
                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q11) rfl
                                 have q62 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q11)
                                 have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62
                                 have q64 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q45 q63 q59
                                 have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q18 rfl
                                 have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q11) rfl
                                 have q67 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q12
                                 have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
                                 have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q27 q68 (RankCircuits.Cash.L.negD _ _ _ q44 q64)
                                 have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                 let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps)
                                 have q72 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.azr ℝ q5 q71)
                                 have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                   (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q74 q43
                                 have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q75 (@RankCircuits.Cash.Proof.azr ℝ q5 q71)
                                 have q77 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q71 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                                   (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                   (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                                 have q79 := fun (q10 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q35 q37 q76 _ _ _ _ q10 q40 q69 q77 (@Eq.refl Bool true)
                                 have q80 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (width r i)
                                 have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q80
                                 have q83 := fun (q4 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ 5 _ (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.packD _ _ q81) q4 rfl
                                 let q85 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                                 let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                                 have q87 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                                 let q91 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                                 let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                                 have q94 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q91)
                                 have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                                 have q96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q95
                                 have q97 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q3) q96
                                 let q98 := RankCircuits.Cash.Proof.pre q2 1 q91
                                 have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q97 q99) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                                 have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q106 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (ticket r i s k)
                                 have q107 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q106
                                 have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 have q115 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q114
                                 let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
                                 have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q115 (@RankCircuits.Cash.Proof.azl ℝ q5 q116)
                                 have q122 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q3 q7 q116 _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q12 _ q7
                                   (@RankCircuits.Cash.Proof.normAtom ℝ q5 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q9) q115 (@RankCircuits.Cash.Proof.ajs ℝ _ q7 q116)) (@divby_rule p r i)
                                 have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                 let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                                 have q126 := @RankCircuits.Cash.Proof.both ℝ _ q116 q7 q86 q125 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q123 q124 q43
                                 have q127 := RankCircuits.Cash.L.negD _ _ 4 q126 (RankCircuits.Cash.L.packD _ _ q122)
                                 have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 have q129 := @RankCircuits.Cash.Proof.both ℝ _ q86 q125 q116 q7 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q114 q128 q43
                                 have q130 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                                 have q131 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
                                 have q132 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q131
                                 have q133 := @RankCircuits.Cash.Proof.left0 ℝ _ q116 q7 q86 RankCircuits.Cash.Proof.z q7 q123 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                                 have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                 let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps)
                                 have q136 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.azr ℝ q5 q135)
                                 have q137 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q135 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps)))
                                 have q139 := fun (q1 : ¬0 ≤ q2 / q3) => have q101 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q100 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                                   have q103 := (RankCircuits.Cash.L.negD _ _ 1 q102 (RankCircuits.Cash.L.packD _ _ q101) :); have q105 := (fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                   (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ 2 q93 (@RankCircuits.Cash.L.topD ℝ q5 q92) q103 (@Eq.refl Bool true) :);
                                   have q108 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q105) (RankCircuits.Cash.L.packD _ _ q107) :); have q110 := (fun (q90 : RankCircuits.Cash.L.D q92 5) =>
                                   RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ 2 q108 q90 q103 (@Eq.refl Bool true) :); have q112 := (fun (q88 : 0 ≤ q3⁻¹) =>
                                   have q89 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                   (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q88 :); have q111 := (RankCircuits.Cash.L.intersect _ 5 _
                                   (RankCircuits.Cash.L.packD _ _ q89) (RankCircuits.Cash.L.refute _ _ q110) :); (RankCircuits.Cash.L.botD _ q111 :) :); have q121 := (fun (q84 : RankCircuits.Cash.L.D q86 5) => have q120 := (fun
                                   (q113 : q3 < 0) => have q118 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q117 q113 :); have q119 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q118)
                                   (RankCircuits.Cash.L.negD _ _ _ q114 q84) :); (RankCircuits.Cash.L.botD _ q119 :) :); (Or.elim q87 q112 q120 :) :);
                                   (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q132 q133 q136 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q83) (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.negD _ _ 4 q129 q127) q137
                                      (@Eq.refl Bool true) :)
                                 exact Classical.byContradiction q139)), div_lt_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                          let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                          have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                          have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                                                                          have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                                                          have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                                                                          have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                                                          have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                                                                          have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                                                          have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                                                                          have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                                          have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                                                                          have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                                                          have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                                                                          have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                                          have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                                                                          have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                                                          have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                                                                          have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                                          have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                                                                          have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                          have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                                                                          have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                          have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                                                                          have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                          have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                                                                          have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                                                          have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                                                                          have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                                                          let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                                                          have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                                                                          let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                                          have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                                                                          have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                          have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                                                                          have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                                                          have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                                                                          have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                          have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                                                                          have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                                                                          have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                          have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52
                                                                                            (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
                                                                                            (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                                                            (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                                                                          have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                                                                          have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                                                                          have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                                                                          have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                          have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                                                                          have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                                                                          have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                                                                          have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                                          have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                                                                          have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                                                                          have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                                                          have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                          have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                                                                          have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                                                          have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                                                            (RankCircuits.Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72
                                                                                            (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                                                                          have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                                                                          have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                                                          have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                                          have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                                                                          have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                                                                          have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                                                                          have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                                                                          have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                                                                          have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                                                                          have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                                                                          have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                                                                          have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                                                                          have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                                                                          have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                                                                          have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                                                          have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                          have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                                                                          have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                                                                          have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                          have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                                                                          have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                                                                          have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                          have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩)
                                                                                            (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                                                          have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                          have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                                                                          have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                                                          have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                                                                          have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                                                                          have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                            (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                                                          have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                                                          have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                                                                          have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                                                                          have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                          let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                                                                          have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                                                          have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                          have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) =>
                                                                                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                                                                          have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                                                                          have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q116 := @RankCircuits.Cash.Proof.aj ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                                                          have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                                                                          have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                                                                          have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q120 := @RankCircuits.Cash.Proof.left1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q44 RankCircuits.Cash.Proof.z q48 q119
                                                                                            (@RankCircuits.Cash.Proof.azr ℝ q2 q48)
                                                                                          let q121 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                                                                          have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                                                          have q124 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121))
                                                                                          have q126 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q120 q123 _ _ 4 _
                                                                                            (RankCircuits.Cash.L.refute _ _ q113) q42 (RankCircuits.Cash.L.packD _ _ q118) q124 (@Eq.refl Bool true)
                                                                                          have q128 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q126)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q39 rfl
                                                                                          have q130 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q128)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q36 rfl
                                                                                          have q132 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q130)
                                                                                            (RankCircuits.Cash.L.refute _ _ q130) q33 rfl
                                                                                          have q134 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q132)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q30 rfl
                                                                                          have q136 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q134)
                                                                                            (RankCircuits.Cash.L.refute _ _ q134) q27 rfl
                                                                                          have q138 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q136)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q24 rfl
                                                                                          have q140 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q138)
                                                                                            (RankCircuits.Cash.L.refute _ _ q138) q21 rfl
                                                                                          have q142 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q140)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q18 rfl
                                                                                          have q144 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q142)
                                                                                            (RankCircuits.Cash.L.refute _ _ q142) q15 rfl
                                                                                          have q146 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q144)
                                                                                            (RankCircuits.Cash.L.refute _ _ q144) q12 rfl
                                                                                          have q148 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q146)
                                                                                            (RankCircuits.Cash.L.refute _ _ q126) q9 rfl
                                                                                          have q150 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q148)
                                                                                            (RankCircuits.Cash.L.refute _ _ q148) q6 rfl
                                                                                          let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                                                                          have q153 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q152
                                                                                          let q155 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                                                          have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                                                                          let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                                                                          let q162 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                                                                          have q164 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q163
                                                                                          have q165 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                          have q166 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨11, 0, 19⟩) rfl
                                                                                          have q167 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 0⟩) rfl
                                                                                          have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q3 rfl
                                                                                          have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                          have q170 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl
                                                                                          have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q3 rfl
                                                                                          have q172 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                          have q173 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q50 q52 q52 q81 q172
                                                                                          have q174 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                            (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                                                                                            (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                          have q175 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q173 q169 q55 q170 q171 q174
                                                                                          have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                          have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q93
                                                                                          have q179 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                                                            (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                          have q180 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q178 q179
                                                                                          have q181 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q165 q175 q166 q167 q168 q180
                                                                                          have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                                                                                          have q183 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.azl ℝ q2 q163)
                                                                                          have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                          have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q185 q186 q93
                                                                                          have q188 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                            (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps))
                                                                                          have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 q188
                                                                                          have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q184 q188
                                                                                          have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                                                          have q192 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q166 q191 (RankCircuits.Cash.L.packD _ _ q76)
                                                                                          have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                                                                                          have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q193 q93
                                                                                          have q195 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 10⟩) rfl
                                                                                          have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q196 q93
                                                                                          have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                                                                                          have q199 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                                                          have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                          have q201 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 20) q200
                                                                                          have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                                                          have q203 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 11) q201 q202
                                                                                          have q204 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 11 20) q203
                                                                                          have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                                                                                          have q206 := @RankCircuits.Cash.Proof.ajs ℝ q2 q163 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                                                                                          have q207 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r))
                                                                                            (RankCircuits.Cash.Proof.normNeg _ _ _ q204 q205) q206
                                                                                          have q208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q207 (And.left (@rate_rule p r))
                                                                                          have q209 := RankCircuits.Cash.L.negD _ _ 5 q197 (RankCircuits.Cash.L.packD _ _ q208)
                                                                                          have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                          have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                                                          have q212 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨0, 20, 10⟩ q162)
                                                                                          have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q212
                                                                                          have q214 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q195 q213 q209
                                                                                          have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q3 rfl
                                                                                          have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                                                          have q217 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q163
                                                                                          have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q217
                                                                                          have q219 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q166 q218 (RankCircuits.Cash.L.negD _ _ _ q194 q214)
                                                                                          have q221 := fun (q161 : RankCircuits.Cash.L.D q163 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q164 q181 q183 q190 _ _ _ _ q161 q192 q219
                                                                                            (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                                                          let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (rate r) 1 q159)
                                                                                          have q224 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q223
                                                                                          let q225 := RankCircuits.Cash.Proof.pre (divby r i) 1 RankCircuits.Cash.Proof.eps
                                                                                          have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q227 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (divby r i)
                                                                                          have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q229 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225)
                                                                                          have q230 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228) q229
                                                                                          have q233 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                                                                          have q234 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q159)
                                                                                          have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                                                                                          have q236 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r)) q233 q235
                                                                                          have q237 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q236 (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228) (@RankCircuits.Cash.Proof.aj ℝ _ q223 _)
                                                                                          have q238 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q237 (@divby_rule p r i)
                                                                                          have q239 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)
                                                                                          have q240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.azr ℝ q2 q223)
                                                                                          let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)) 1 RankCircuits.Cash.Proof.eps
                                                                                          have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                                                          have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.azl ℝ q2 q244)
                                                                                          have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                                                                                          let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
                                                                                          have q250 := @RankCircuits.Cash.Proof.both ℝ _ q248 q249 (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨0, 1, 0⟩ q241) q244 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q246 q247 q93
                                                                                          have q251 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q248 q249)
                                                                                          have q255 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                                                                          have q256 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                                                                          have q257 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                                                                                          have q258 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q256 q257
                                                                                          have q259 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q258
                                                                                          have q261 := fun (q254 : RankCircuits.Cash.L.D q223 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ 5 _
                                                                                            (RankCircuits.Cash.L.refute _ _ q221) q259 q254 rfl
                                                                                          have q265 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                                                                          have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q267 := @RankCircuits.Cash.Proof.aj ℝ q2 q160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155)
                                                                                          have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266) q267
                                                                                          have q269 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 (And.left (@width_rule p r i))
                                                                                          have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q271 q93
                                                                                          have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q269)
                                                                                          have q274 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                                                                          have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          have q276 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159) q156 q160 RankCircuits.Cash.Proof.z q156 q275
                                                                                            (@RankCircuits.Cash.Proof.azl ℝ q2 q156)
                                                                                          let q277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                                                                          have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          let q279 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
                                                                                          have q281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.azr ℝ q2 q280)
                                                                                          have q282 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277))
                                                                                          have q285 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q265 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                                                                          have q286 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                                                                          have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 q286
                                                                                          have q288 := @RankCircuits.Cash.L.packD ℝ _ q156 RankCircuits.Cash.Proof.Kind.ge q287
                                                                                          have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                                                                          have q291 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q290 q114 q38
                                                                                          have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q35
                                                                                          have q293 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q292 q114 q32
                                                                                          have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q293 q29
                                                                                          have q295 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q294 q114 q26
                                                                                          have q296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q295 q23
                                                                                          have q297 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q296 q114 q20
                                                                                          have q298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q17
                                                                                          have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q298 q14
                                                                                          have q300 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q299 q114 q11
                                                                                          have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q300 q8
                                                                                          have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q5
                                                                                          have q303 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q302 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266) (@RankCircuits.Cash.Proof.aj ℝ _ q152 _)
                                                                                          have q304 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q303 (Stage.cast_A p)
                                                                                          have q305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azr ℝ q2 q152)
                                                                                          have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          let q307 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q152) 1 RankCircuits.Cash.Proof.eps
                                                                                          let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                                                                                          have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.azl ℝ q2 q308)
                                                                                          have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                          have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                          let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307
                                                                                          have q313 := @RankCircuits.Cash.Proof.both ℝ _ q280 q312 (RankCircuits.Cash.Proof.leaf
                                                                                            ⟨0, 1, 0⟩ q279) q308 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q310 q311 q93
                                                                                          have q314 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 q312)
                                                                                          have q318 := fun (q1 : ¬0 < divby r i) => have q231 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q230
                                                                                            (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q232 := (RankCircuits.Cash.L.negD _ _ 5 q226 (RankCircuits.Cash.L.packD _ _ q231) :);
                                                                                            have q253 := (fun (q222 : RankCircuits.Cash.L.D q223 1) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q224 q239 q240 q245 _ 6 4 7 q222 q232
                                                                                            (RankCircuits.Cash.L.packD _ _ q238) (RankCircuits.Cash.L.negD _ _ _ q250 q251) (@Eq.refl Bool true) :);
                                                                                            have q262 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q253) (RankCircuits.Cash.L.refute _ _ q261) :); have q264 := (fun
                                                                                            (q158 : RankCircuits.Cash.L.D q160 (nat_lit 3)) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ _ _
                                                                                            (RankCircuits.Cash.L.refute _ _ q221) q158 q262 (@Eq.refl Bool true) :); have q284 := (fun (q154 : RankCircuits.Cash.L.D q156 (nat_lit 1)) =>
                                                                                            RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q274 q276 q281 _ _ 6 _ q154 (RankCircuits.Cash.L.refute _ _ q264) q273 q282
                                                                                            (@Eq.refl Bool true) :); have q289 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q284) q288 :); have q316 := (fun
                                                                                            (q151 : RankCircuits.Cash.L.D q152 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q153 q157 q305 q309 _ _ 4 7 q151 q289
                                                                                            (RankCircuits.Cash.L.packD _ _ q304) (RankCircuits.Cash.L.negD _ _ _ q313 q314) (@Eq.refl Bool true) :);
                                                                                            (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150)
                                                                                               (RankCircuits.Cash.L.refute _ _ q316) rfl :)
                                                                                          exact Classical.byContradiction q318)), e, ticket]
    exact_mod_cast (Nat.add_lt_add_left hs _).trans_le (by
      rw [←Nat.succ_mul]
      exact Nat.mul_le_mul_right _ k.isLt)
  exact min_eq_left (by omega)

theorem send_mono (i s) : Monotone (r.send i s) := by
  intro k l h
  unfold send stamp
  rw [Fin.mk_le_mk]
  have : r.ticket i s k ≤ r.ticket i s l :=
    by
      unfold ticket
      have : k.val ≤ l.val := h
      gcongr
  have : 0 ≤ r.divby i := by (set_option backward.isDefEq.respectTransparency false in
                              let q3 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                              let q4 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (rate r) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps))
                              let q6 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                              let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                              have q8 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q7
                              have q9 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q10 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q11 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨4, 0, 0⟩) rfl
                              have q12 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨5, 0, 0⟩) rfl
                              have q13 := @RankCircuits.Cash.Proof.epsL ℝ q3 RankCircuits.Cash.Proof.eps
                              have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q13 rfl
                              have q15 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                              have q16 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨2, 0, 0⟩) rfl
                              have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q13 rfl
                              have q18 := @RankCircuits.Cash.Proof.aLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q19 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q15 q15 q16 q16 q17 q18
                              have q20 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q21 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q19 q10 q11 q12 q14 q20
                              have q22 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨11, 0, 19⟩) rfl
                              have q23 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 0⟩) rfl
                              have q24 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q13 rfl
                              have q25 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                              have q26 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q27 := @RankCircuits.Cash.Proof.azl ℝ q3 RankCircuits.Cash.Proof.z
                              have q28 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q25 q26 q27
                              have q29 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                              have q30 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q9 q21 q22 q23 q24 (RankCircuits.Cash.Proof.left0 _ _ _ _ _ q28 q29)
                              have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                              have q32 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q31 (@RankCircuits.Cash.Proof.azl ℝ q3 q7)
                              have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q34 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                              have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                                (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q36 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q34 q35 q27
                              have q37 := @RankCircuits.Cash.Proof.azr ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps))
                              have q38 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q36 q37) q33 q37
                              have q39 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q13 rfl
                              have q40 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨1, 0, 0⟩) rfl
                              have q41 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q22 q39 (RankCircuits.Cash.L.packD _ _ q40)
                              have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q43 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                              have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q42 q43 q27
                              have q45 := @RankCircuits.Cash.Proof.hpos ℝ q3 (⟨20, 0, 10⟩) rfl
                              have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q31 q46 q27
                              have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                              have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                              have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q13 rfl
                              have q51 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 20) q50
                              have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q13 rfl
                              have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q3 11) q51 q52
                              have q54 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q3 11 20) q53
                              have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                              have q56 := @RankCircuits.Cash.Proof.ajs ℝ q3 q7 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                              have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q55) q56
                              have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 (And.left (@rate_rule p r))
                              have q59 := RankCircuits.Cash.L.negD _ _ 5 q47 (RankCircuits.Cash.L.packD _ _ q58)
                              have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q13 rfl
                              have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                              have q62 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q6)
                              have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62
                              have q64 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q45 q63 q59
                              have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q13 rfl
                              have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q3 q6) rfl
                              have q67 := @RankCircuits.Cash.Proof.aj ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q7
                              have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
                              have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q22 q68 (RankCircuits.Cash.L.negD _ _ _ q44 q64)
                              have q71 := fun (q5 : RankCircuits.Cash.L.D q7 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q8 q30 q32 q38 _ _ _ _ q5 q41 q69 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                              have q72 := @RankCircuits.Cash.Rules.natNonneg ℝ q3 (width r i)
                              have q73 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q27) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q72
                              have q75 := fun (q2 : RankCircuits.Cash.L.D q4 2) => RankCircuits.Cash.L.Product.conflict _ _ _ (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.preL ℝ _ _ _ _ _ 1
                                (@RankCircuits.Cash.Proof.epsL ℝ _ _)) rfl) _ 5 _ (RankCircuits.Cash.L.refute _ _ q71) (RankCircuits.Cash.L.packD _ _ q73) q2 rfl
                              let q76 := RankCircuits.Cash.Proof.pre (divby r i) 1 RankCircuits.Cash.Proof.eps
                              have q77 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              have q78 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (divby r i)
                              have q79 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q80 := @RankCircuits.Cash.Proof.azl ℝ q3 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76)
                              have q81 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q3) (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q79) q80
                              have q84 := @RankCircuits.Cash.Proof.normAtom ℝ q3 (Nat.cast (width r i))
                              have q85 := @RankCircuits.Cash.Proof.epsL ℝ q3 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps)
                              have q86 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 q85
                              have q87 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
                              have q88 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q3 (rate r)) q84 q87
                              have q89 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q88 (RankCircuits.Cash.Proof.normNeg _ _ _ q78 q79) (@RankCircuits.Cash.Proof.aj ℝ _ q4 _)
                              have q90 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q89 (@divby_rule p r i)
                              have q91 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q4
                              let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q76
                              have q93 := @RankCircuits.Cash.L.linkAtom ℝ q3 RankCircuits.Cash.L.Rules.realLaw q92
                              have q94 := @RankCircuits.Cash.Proof.left1 ℝ _ q4 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q76) q92 RankCircuits.Cash.Proof.z q4 q77 (@RankCircuits.Cash.Proof.azr ℝ q3 q4)
                              let q95 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q92) 1 RankCircuits.Cash.Proof.eps
                              have q96 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q95 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q97 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q4) 1 RankCircuits.Cash.Proof.eps
                              let q98 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q97
                              have q99 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q96 (@RankCircuits.Cash.Proof.azl ℝ q3 q98)
                              have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q95 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                              have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q3 q97 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                              let q102 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q95
                              let q103 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q97
                              have q104 := @RankCircuits.Cash.Proof.both ℝ _ q102 q103 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q95) q98 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q100 q101 q27
                              have q105 := @RankCircuits.Cash.L.topD ℝ q3 (RankCircuits.Cash.Proof.node q102 q103)
                              have q107 := fun (q1 : ¬0 ≤ divby r i) => have q82 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q81 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :);
                                have q83 := (RankCircuits.Cash.L.negD _ _ 1 q77 (RankCircuits.Cash.L.packD _ _ q82) :);
                                (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q91 q93 q94 q99 _ 2 4 7 (RankCircuits.Cash.L.refute _ _ q75) q83 (RankCircuits.Cash.L.packD _ _ q90) (RankCircuits.Cash.L.negD _ _ _ q104 q105)
                                   (@Eq.refl Bool true) :)
                              exact Classical.byContradiction q107)
  gcongr

set_option maxHeartbeats 4000000 in
theorem send_range (hs : s < r.width i) (k) :
    (r.send i s k).val * r.divby i ≤ r.ticket i s k ∧
    r.ticket i s k < ((r.send i s k).val + 1 : ℝ) * r.divby i := by
  rw [send_stamp _ hs, stamp, ← le_div_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                 have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                 have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                                 have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                 have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                                 have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                 have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                                 have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                 have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                                 have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                 have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                                 have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                 have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                                 have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                 have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                                 have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                 have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                                 have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                 have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                                 have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                 have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                                 have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                 have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                                 have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                 have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                                 have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                 have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                                 have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                 let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                                 let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                 have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                                 let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                                 let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                 have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                                 have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                                 have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                 have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                                 have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                 have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                                 have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                                 have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                 have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                   (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                   (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                                 have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                                 have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                                 have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                                 have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                 have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                                 have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                                 have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                                 have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                 have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                                 have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                                 have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                 have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                 have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                                 have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                 have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                                   ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                                 have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                                 have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                 have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                 have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                                 have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                                 have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                                 have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                                 have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                                 have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                                 have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                                 have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                                 have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                                 have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                                 have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                                 have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                 have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                                 have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                                 have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                 have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                                 have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                                 have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                                 have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                 have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                 have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                                 have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                 have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                                 have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                                 have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                 have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                 have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                                 have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                                 have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                 let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                                 have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                 have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                   (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                 have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                                 have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                                 have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q116 := @RankCircuits.Cash.Proof.aj ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                 have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                                 have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                                 have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q120 := @RankCircuits.Cash.Proof.left1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43) q44 RankCircuits.Cash.Proof.z q48 q119 (@RankCircuits.Cash.Proof.azr ℝ q2 q48)
                                                 let q121 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                                 have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                 have q124 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121))
                                                 have q126 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q120 q123 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                                                   (RankCircuits.Cash.L.packD _ _ q118) q124 (@Eq.refl Bool true)
                                                 have q128 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q39 rfl
                                                 have q130 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q126) q36 rfl
                                                 have q132 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q33 rfl
                                                 have q134 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q126) q30 rfl
                                                 have q136 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q27 rfl
                                                 have q138 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q126) q24 rfl
                                                 have q140 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q21 rfl
                                                 have q142 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q126) q18 rfl
                                                 have q144 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q15 rfl
                                                 have q146 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q12 rfl
                                                 have q148 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q126) q9 rfl
                                                 have q150 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                                   RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q6 rfl
                                                 let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                                 have q153 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q152
                                                 let q155 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                                 let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                 have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                                 let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                                 let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                                 let q162 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                                                 let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                                 have q164 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q163
                                                 have q165 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 have q166 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨11, 0, 19⟩) rfl
                                                 have q167 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 0⟩) rfl
                                                 have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q3 rfl
                                                 have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                 have q170 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl
                                                 have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q3 rfl
                                                 have q172 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q173 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q50 q52 q52 q81 q172
                                                 have q174 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                   (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                 have q175 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q173 q169 q55 q170 q171 q174
                                                 have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                 have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q93
                                                 have q179 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                 have q180 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q178 q179
                                                 have q181 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q165 q175 q166 q167 q168 q180
                                                 have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                                                 have q183 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.azl ℝ q2 q163)
                                                 have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                 have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                   ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q185 q186 q93
                                                 have q188 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps))
                                                 have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 q188
                                                 have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q184 q188
                                                 have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                 have q192 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q166 q191 (RankCircuits.Cash.L.packD _ _ q76)
                                                 have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                                                 have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q193 q93
                                                 have q195 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 10⟩) rfl
                                                 have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q196 q93
                                                 have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                                                 have q199 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                 have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q3 rfl
                                                 have q201 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 20) q200
                                                 have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                 have q203 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 11) q201 q202
                                                 have q204 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 11 20) q203
                                                 have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                                                 have q206 := @RankCircuits.Cash.Proof.ajs ℝ q2 q163 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                                                 have q207 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q204 q205) q206
                                                 have q208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q207 (And.left (@rate_rule p r))
                                                 have q209 := RankCircuits.Cash.L.negD _ _ 5 q197 (RankCircuits.Cash.L.packD _ _ q208)
                                                 have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q3 rfl
                                                 have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                 have q212 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q162)
                                                 have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q212
                                                 have q214 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q195 q213 q209
                                                 have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q3 rfl
                                                 have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                 have q217 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q163
                                                 have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q217
                                                 have q219 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q166 q218 (RankCircuits.Cash.L.negD _ _ _ q194 q214)
                                                 have q221 := fun (q161 : RankCircuits.Cash.L.D q163 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q164 q181 q183 q190 _ _ _ _ q161 q192 q219 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                 let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (rate r) 1 q159)
                                                 have q224 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q223
                                                 let q225 := RankCircuits.Cash.Proof.pre (divby r i) 1 RankCircuits.Cash.Proof.eps
                                                 have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q227 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (divby r i)
                                                 have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q229 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225)
                                                 have q230 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228) q229
                                                 have q233 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                                 have q234 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q159)
                                                 have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                                                 have q236 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r)) q233 q235
                                                 have q237 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q236 (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228) (@RankCircuits.Cash.Proof.aj ℝ _ q223 _)
                                                 have q238 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q237 (@divby_rule p r i)
                                                 have q239 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)
                                                 have q240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.azr ℝ q2 q223)
                                                 let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)) 1 RankCircuits.Cash.Proof.eps
                                                 have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                                 let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                 have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.azl ℝ q2 q244)
                                                 have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                                                 let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
                                                 have q250 := @RankCircuits.Cash.Proof.both ℝ _ q248 q249 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q241) q244 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q246 q247 q93
                                                 have q251 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q248 q249)
                                                 have q255 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                                 have q256 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                                 have q257 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                                                 have q258 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q256 q257
                                                 have q259 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q258
                                                 have q261 := fun (q254 : RankCircuits.Cash.L.D q223 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ 5 _ (RankCircuits.Cash.L.refute _ _ q221) q259 q254 rfl
                                                 have q265 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                                 have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q267 := @RankCircuits.Cash.Proof.aj ℝ q2 q160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155)
                                                 have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266) q267
                                                 have q269 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 (And.left (@width_rule p r i))
                                                 have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q271 q93
                                                 have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q269)
                                                 have q274 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                                 have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 have q276 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159) q156 q160 RankCircuits.Cash.Proof.z q156 q275 (@RankCircuits.Cash.Proof.azl ℝ q2 q156)
                                                 let q277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                                 have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q279 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps
                                                 let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
                                                 have q281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.azr ℝ q2 q280)
                                                 have q282 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277))
                                                 have q285 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q265 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                                 have q286 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                                 have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 q286
                                                 have q288 := @RankCircuits.Cash.L.packD ℝ _ q156 RankCircuits.Cash.Proof.Kind.ge q287
                                                 have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                                 have q291 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q290 q114 q38
                                                 have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q35
                                                 have q293 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q292 q114 q32
                                                 have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q293 q29
                                                 have q295 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q294 q114 q26
                                                 have q296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q295 q23
                                                 have q297 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q296 q114 q20
                                                 have q298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q17
                                                 have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q298 q14
                                                 have q300 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q299 q114 q11
                                                 have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q300 q8
                                                 have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q5
                                                 have q303 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q302 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266) (@RankCircuits.Cash.Proof.aj ℝ _ q152 _)
                                                 have q304 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q303 (Stage.cast_A p)
                                                 have q305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azr ℝ q2 q152)
                                                 have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q307 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q152) 1 RankCircuits.Cash.Proof.eps
                                                 let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                                                 have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.azl ℝ q2 q308)
                                                 have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                 have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                 let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307
                                                 have q313 := @RankCircuits.Cash.Proof.both ℝ _ q280 q312 (RankCircuits.Cash.Proof.leaf
                                                   ⟨0, 1, 0⟩ q279) q308 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q310 q311 q93
                                                 have q314 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 q312)
                                                 have q318 := fun (q1 : ¬0 < divby r i) => have q231 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q230 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
                                                   have q232 := (RankCircuits.Cash.L.negD _ _ 5 q226 (RankCircuits.Cash.L.packD _ _ q231) :); have q253 := (fun (q222 : RankCircuits.Cash.L.D q223 1) =>
                                                   RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q224 q239 q240 q245 _ 6 4 7 q222 q232 (RankCircuits.Cash.L.packD _ _ q238) (RankCircuits.Cash.L.negD _ _ _ q250 q251)
                                                   (@Eq.refl Bool true) :); have q262 := (RankCircuits.Cash.L.intersect _ _ _ (RankCircuits.Cash.L.refute _ _ q253) (RankCircuits.Cash.L.refute _ _ q261) :); have q264 := (fun
                                                   (q158 : RankCircuits.Cash.L.D q160 (nat_lit 3)) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ _ _ (RankCircuits.Cash.L.refute _ _ q221) q158 q262 (@Eq.refl Bool true) :);
                                                   have q284 := (fun (q154 : RankCircuits.Cash.L.D q156 (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q274 q276 q281 _ _ 6 _ q154
                                                   (RankCircuits.Cash.L.refute _ _ q264) q273 q282 (@Eq.refl Bool true) :); have q289 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q284) q288 :); have q316 := (fun
                                                   (q151 : RankCircuits.Cash.L.D q152 3) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q153 q157 q305 q309 _ _ 4 7 q151 q289 (RankCircuits.Cash.L.packD _ _ q304)
                                                   (RankCircuits.Cash.L.negD _ _ _ q313 q314) (@Eq.refl Bool true) :);
                                                   (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q316) rfl :)
                                                 exact Classical.byContradiction q318)), ← div_lt_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                            let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                                                                            have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                                                                            have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                                                                                            have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                                                                            have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                                                                                            have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                                                                            have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                                                                                            have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                                                                            have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                                                                                            have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                                                                            have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                                                                                            have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                                                                            have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                                                                                            have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                                                                            have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                                                                                            have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                                                                            have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                                                                                            have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                                                                            have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                                                                                            have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                                                                            have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                                                                                            have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                                                                            have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                                                                                            have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                                                                            have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                                                                                            have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                                                                            have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                                                                                            have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                                                                            let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                                                                            have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                                                                                            let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                                                                            have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                                                                                            have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                                                                                            have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                                                                            have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                                                                                            have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                                                                            have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                                                                                            have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                                                                                            have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                                                                            have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52
                                                                                                              (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl) (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl))
                                                                                                              (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                                                                              (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                                                                                            have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                                                                                            have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                                                                                            have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                                                                                            have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                                                                            have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                                                                                            have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                                                                                            have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                                                                                            have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                                                                            have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                                                                                            have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                                                                                            have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                                                                            have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                                            have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                                                                                            have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                                                                            have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                                                                              (RankCircuits.Cash.Proof.leaf ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72
                                                                                                              (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                                                                                            have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                                                                                            have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                                                                            have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                                                                            have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                                                                                            have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                                                                                            have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                                                                                            have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                                                                                            have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                                                                                            have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                                                                                            have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                                                                                            have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                                                                                            have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                                                                                            have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                                                                                            have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                                                                                            have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                                                                            have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                                                                                            have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                                                                                            have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                                                                            have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                                                                                            have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                                                                                            have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                                            have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩)
                                                                                                              (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                                                                            have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                                                                            have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                                                                                            have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                                                                            have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                                                                                            have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                                                                                            have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩)
                                                                                                              (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                                                                            have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                                                                            have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                                                                                            have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                                                                                            have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                                                                            let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                                                                                            have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                                                                            have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩
                                                                                                              (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                                                                            have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) =>
                                                                                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                                                                                            have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                                                                                            have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q116 := @RankCircuits.Cash.Proof.aj ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                                                                            have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                                                                                            have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                                                                                            have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q120 := @RankCircuits.Cash.Proof.left1 ℝ _ q48 (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨0, 1, 0⟩ q43) q44 RankCircuits.Cash.Proof.z q48 q119 (@RankCircuits.Cash.Proof.azr ℝ q2 q48)
                                                                                                            let q121 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                                                                                            have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q121 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q123 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q122 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                                                                            have q124 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q121))
                                                                                                            have q126 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q120 q123 _ _ 4 _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q113) q42 (RankCircuits.Cash.L.packD _ _ q118) q124 (@Eq.refl Bool true)
                                                                                                            have q128 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q126) (RankCircuits.Cash.L.refute _ _ q126) q39 rfl
                                                                                                            have q130 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q128) (RankCircuits.Cash.L.refute _ _ q126) q36 rfl
                                                                                                            have q132 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q33 rfl
                                                                                                            have q134 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q126) q30 rfl
                                                                                                            have q136 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q27 rfl
                                                                                                            have q138 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q126) q24 rfl
                                                                                                            have q140 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q21 rfl
                                                                                                            have q142 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q126) q18 rfl
                                                                                                            have q144 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q15 rfl
                                                                                                            have q146 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q144) q12 rfl
                                                                                                            have q148 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q126) q9 rfl
                                                                                                            have q150 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) => RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q6 rfl
                                                                                                            let q152 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                                                                                            have q153 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q152
                                                                                                            let q155 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q155
                                                                                                            have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                                                                                            let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                                                                                            let q162 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q163 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q162
                                                                                                            have q164 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q163
                                                                                                            have q165 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            have q166 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨11, 0, 19⟩) rfl
                                                                                                            have q167 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 0⟩) rfl
                                                                                                            have q168 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q3 rfl
                                                                                                            have q169 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            have q170 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨5, 0, 0⟩) rfl
                                                                                                            have q171 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q3 rfl
                                                                                                            have q172 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                            have q173 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q50 q50 q52 q52 q81 q172
                                                                                                            have q174 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                              (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                            have q175 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q173 q169 q55 q170 q171 q174
                                                                                                            have q176 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                                                                                            have q177 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q178 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q176 q177 q93
                                                                                                            have q179 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                                                                                                            have q180 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q178 q179
                                                                                                            have q181 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q165 q175 q166 q167 q168 q180
                                                                                                            have q182 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                                                                                                            have q183 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q182 (@RankCircuits.Cash.Proof.azl ℝ q2 q163)
                                                                                                            have q184 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                                                                                                            have q186 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q187 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q185 q186 q93
                                                                                                            have q188 := @RankCircuits.Cash.Proof.azr ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                                                                                                              (RankCircuits.Cash.L.Lg q163) 1 RankCircuits.Cash.Proof.eps))
                                                                                                            have q189 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q187 q188
                                                                                                            have q190 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q189 q184 q188
                                                                                                            have q191 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                                                                            have q192 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q166 q191 (RankCircuits.Cash.L.packD _ _ q76)
                                                                                                            have q193 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                                                                                                            have q194 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q193 q93
                                                                                                            have q195 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨20, 0, 10⟩) rfl
                                                                                                            have q196 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q162 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q197 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q182 q196 q93
                                                                                                            have q198 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                                                                                                            have q199 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                                                                                                            have q200 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                                            have q201 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 20) q200
                                                                                                            have q202 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q3 rfl
                                                                                                            have q203 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 11) q201 q202
                                                                                                            have q204 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q2 11 20) q203
                                                                                                            have q205 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                                                                                                            have q206 := @RankCircuits.Cash.Proof.ajs ℝ q2 q163 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                                                                                                            have q207 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r))
                                                                                                              (RankCircuits.Cash.Proof.normNeg _ _ _ q204 q205) q206
                                                                                                            have q208 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q207 (And.left (@rate_rule p r))
                                                                                                            have q209 := RankCircuits.Cash.L.negD _ _ 5 q197 (RankCircuits.Cash.L.packD _ _ q208)
                                                                                                            have q210 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q3 rfl
                                                                                                            have q211 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩)
                                                                                                              (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                                                                            have q212 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                                                                              (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q162)
                                                                                                            have q213 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q210 q211 q212
                                                                                                            have q214 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q195 q213 q209
                                                                                                            have q215 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q3 rfl
                                                                                                            have q216 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩)
                                                                                                              (@RankCircuits.Cash.Proof.epsR ℝ q2 q162) rfl
                                                                                                            have q217 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q163
                                                                                                            have q218 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q215 q216 q217
                                                                                                            have q219 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q166 q218 (RankCircuits.Cash.L.negD _ _ _ q194 q214)
                                                                                                            have q221 := fun (q161 : RankCircuits.Cash.L.D q163 6) =>
                                                                                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q164 q181 q183 q190 _ _ _ _ q161 q192 q219 (@RankCircuits.Cash.L.topD ℝ _ _) rfl
                                                                                                            let q223 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (rate r) 1 q159)
                                                                                                            have q224 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q223
                                                                                                            let q225 := RankCircuits.Cash.Proof.pre (divby r i) 1 RankCircuits.Cash.Proof.eps
                                                                                                            have q226 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q227 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (divby r i)
                                                                                                            have q228 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q225 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q229 := @RankCircuits.Cash.Proof.azl ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q225)
                                                                                                            have q230 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2)
                                                                                                              (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228) q229
                                                                                                            have q233 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                                                                                            have q234 := RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q2 q159)
                                                                                                            have q235 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q234 rfl
                                                                                                            have q236 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q2 (rate r)) q233 q235
                                                                                                            have q237 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q236 (RankCircuits.Cash.Proof.normNeg _ _ _ q227 q228)
                                                                                                              (@RankCircuits.Cash.Proof.aj ℝ _ q223 _)
                                                                                                            have q238 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q237 (@divby_rule p r i)
                                                                                                            have q239 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q225)
                                                                                                            have q240 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q226 (@RankCircuits.Cash.Proof.azr ℝ q2 q223)
                                                                                                            let q241 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨1, 0, 0⟩ q225)) 1 RankCircuits.Cash.Proof.eps
                                                                                                            have q242 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            let q243 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q223) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q244 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q243
                                                                                                            have q245 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q242 (@RankCircuits.Cash.Proof.azl ℝ q2 q244)
                                                                                                            have q246 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q241 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q247 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q243 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            let q248 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q241
                                                                                                            let q249 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q243
                                                                                                            have q250 := @RankCircuits.Cash.Proof.both ℝ _ q248 q249 (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨0, 1, 0⟩ q241) q244 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q246 q247 q93
                                                                                                            have q251 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q248 q249)
                                                                                                            have q255 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                                                                                            have q256 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                                                                                            have q257 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                                                                                                            have q258 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q256 q257
                                                                                                            have q259 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q258
                                                                                                            have q261 := fun (q254 : RankCircuits.Cash.L.D q223 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ 5 _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q221) q259 q254 rfl
                                                                                                            have q265 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                                                                                            have q266 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q267 := @RankCircuits.Cash.Proof.aj ℝ q2 q160 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q155)
                                                                                                            have q268 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q233 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266) q267
                                                                                                            have q269 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q268 (And.left (@width_rule p r i))
                                                                                                            have q270 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q271 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q155 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q272 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q270 q271 q93
                                                                                                            have q273 := RankCircuits.Cash.L.negD _ _ 5 q272 (RankCircuits.Cash.L.packD _ _ q269)
                                                                                                            have q274 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                                                                                            have q275 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            have q276 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨0, 1, 0⟩ q159) q156 q160 RankCircuits.Cash.Proof.z q156 q275 (@RankCircuits.Cash.Proof.azl ℝ q2 q156)
                                                                                                            let q277 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                                                                                            have q278 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q277 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            let q279 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q280 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q279
                                                                                                            have q281 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q278 (@RankCircuits.Cash.Proof.azr ℝ q2 q280)
                                                                                                            have q282 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q277))
                                                                                                            have q285 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q265 q255 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                                                                                            have q286 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                                                                                            have q287 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q285 q286
                                                                                                            have q288 := @RankCircuits.Cash.L.packD ℝ _ q156 RankCircuits.Cash.Proof.Kind.ge q287
                                                                                                            have q290 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                                                                                            have q291 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q290 q114 q38
                                                                                                            have q292 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q291 q35
                                                                                                            have q293 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q292 q114 q32
                                                                                                            have q294 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q293 q29
                                                                                                            have q295 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q294 q114 q26
                                                                                                            have q296 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q295 q23
                                                                                                            have q297 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q296 q114 q20
                                                                                                            have q298 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q297 q17
                                                                                                            have q299 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q298 q14
                                                                                                            have q300 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q299 q114 q11
                                                                                                            have q301 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q300 q8
                                                                                                            have q302 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q301 q5
                                                                                                            have q303 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q302 (RankCircuits.Cash.Proof.normNeg _ _ _ q265 q266)
                                                                                                              (@RankCircuits.Cash.Proof.aj ℝ _ q152 _)
                                                                                                            have q304 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q303 (Stage.cast_A p)
                                                                                                            have q305 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q271 (@RankCircuits.Cash.Proof.azr ℝ q2 q152)
                                                                                                            have q306 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            let q307 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q152) 1 RankCircuits.Cash.Proof.eps
                                                                                                            let q308 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q307
                                                                                                            have q309 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q306 (@RankCircuits.Cash.Proof.azl ℝ q2 q308)
                                                                                                            have q310 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q279 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                                                                            have q311 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q307 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                                                                            let q312 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q307
                                                                                                            have q313 := @RankCircuits.Cash.Proof.both ℝ _ q280 q312 (RankCircuits.Cash.Proof.leaf
                                                                                                              ⟨0, 1, 0⟩ q279) q308 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q310 q311 q93
                                                                                                            have q314 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q280 q312)
                                                                                                            have q318 := fun (q1 : ¬0 < divby r i) => have q231 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q230
                                                                                                              (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q232 := (RankCircuits.Cash.L.negD _ _ 5 q226
                                                                                                              (RankCircuits.Cash.L.packD _ _ q231) :); have q253 := (fun (q222 : RankCircuits.Cash.L.D q223 1) =>
                                                                                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q224 q239 q240 q245 _ 6 4 7 q222 q232 (RankCircuits.Cash.L.packD _ _ q238)
                                                                                                              (RankCircuits.Cash.L.negD _ _ _ q250 q251) (@Eq.refl Bool true) :); have q262 := (RankCircuits.Cash.L.intersect _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q253) (RankCircuits.Cash.L.refute _ _ q261) :); have q264 := (fun
                                                                                                              (q158 : RankCircuits.Cash.L.D q160 (nat_lit 3)) => RankCircuits.Cash.L.Product.conflict _ _ _ q235 _ _ _
                                                                                                              (RankCircuits.Cash.L.refute _ _ q221) q158 q262 (@Eq.refl Bool true) :); have q284 := (fun (q154 : RankCircuits.Cash.L.D q156
                                                                                                              (nat_lit 1)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q274 q276 q281 _ _ 6 _ q154
                                                                                                              (RankCircuits.Cash.L.refute _ _ q264) q273 q282 (@Eq.refl Bool true) :); have q289 := (RankCircuits.Cash.L.intersect _ _ 5
                                                                                                              (RankCircuits.Cash.L.refute _ _ q284) q288 :); have q316 := (fun (q151 : RankCircuits.Cash.L.D q152 3) =>
                                                                                                              RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q153 q157 q305 q309 _ _ 4 7 q151 q289 (RankCircuits.Cash.L.packD _ _ q304)
                                                                                                              (RankCircuits.Cash.L.negD _ _ _ q313 q314) (@Eq.refl Bool true) :);
                                                                                                              (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q150)
                                                                                                                 (RankCircuits.Cash.L.refute _ _ q316) rfl :)
                                                                                                            exact Classical.byContradiction q318))]
  exact ⟨Nat.floor_le (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 : ℝ := Nat.cast (ticket r i s k)
                           let q3 := divby r i
                           let q5 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                           let q6 := RankCircuits.Cash.Proof.pre (rate r) 1 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps)
                           let q7 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q6
                           have q8 := @RankCircuits.Cash.Proof.epsL ℝ q5 (RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps)
                           have q9 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preL (rate r) _ _ _ 1 q8) rfl
                           let q11 := RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps
                           let q12 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q11
                           have q13 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q12
                           have q14 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q15 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q16 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨4, 0, 0⟩) rfl
                           have q17 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨5, 0, 0⟩) rfl
                           have q18 := @RankCircuits.Cash.Proof.epsL ℝ q5 RankCircuits.Cash.Proof.eps
                           have q19 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨5, 0, 0⟩) (⟨20, 0, 0⟩) q18 rfl
                           have q20 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                           have q21 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨2, 0, 0⟩) rfl
                           have q22 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q18 rfl
                           have q23 := @RankCircuits.Cash.Proof.aLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                             (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                           have q24 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q20 q20 q21 q21 q22 q23
                           have q25 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q26 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q24 q15 q16 q17 q19 q25
                           have q27 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨11, 0, 19⟩) rfl
                           have q28 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨20, 0, 0⟩) rfl
                           have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 0⟩) (⟨11, 0, 0⟩) q18 rfl
                           have q30 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 2, 0⟩)
                             (⟨2, 0, 0⟩) rfl
                           have q31 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩)
                             (⟨1, 0, 0⟩) rfl
                           have q32 := @RankCircuits.Cash.Proof.azr ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q33 := @RankCircuits.Cash.Proof.azl ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                             ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))
                           have q34 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q30 (RankCircuits.Cash.Proof.left1 _ _ _ _ _ q31 q32) q33
                           have q35 := RankCircuits.Cash.L.ratio _ _ _ _ _ _ q14 q26 q27 q28 q29 q34
                           have q36 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨0, 11, 19⟩) (⟨11, 0, 19⟩) rfl
                           have q37 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q36 (@RankCircuits.Cash.Proof.azl ℝ q5 q12)
                           have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨11, 0, 19⟩) (⟨11, 0, 19⟩) q18 rfl
                           have q39 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨1, 0, 0⟩) rfl
                           have q40 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q27 q38 (RankCircuits.Cash.L.packD _ _ q39)
                           have q41 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q42 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨0, 20, 10⟩) (⟨20, 0, 10⟩) rfl
                           have q43 := @RankCircuits.Cash.Proof.azl ℝ q5 RankCircuits.Cash.Proof.z
                           have q44 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q41 q42 q43
                           have q45 := @RankCircuits.Cash.Proof.hpos ℝ q5 (⟨20, 0, 10⟩) rfl
                           have q46 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q47 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q36 q46 q43
                           have q48 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
                           have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 18)
                           have q50 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 0⟩) (⟨1, 0, 19⟩) (⟨1, 0, 0⟩) q18 rfl
                           have q51 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 20) q50
                           have q52 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 19⟩) (⟨11, 0, 19⟩) q18 rfl
                           have q53 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q5 11) q51 q52
                           have q54 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 11 20) q53
                           have q55 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 RankCircuits.Cash.Proof.eps (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) rfl
                           have q56 := @RankCircuits.Cash.Proof.ajs ℝ q5 q12 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps)
                           have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 (rate r)) (RankCircuits.Cash.Proof.normNeg _ _ _ q54 q55) q56
                           have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q57 (And.left (@rate_rule p r))
                           have q59 := RankCircuits.Cash.L.negD _ _ 5 q47 (RankCircuits.Cash.L.packD _ _ q58)
                           have q60 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 19⟩) (⟨20, 0, 10⟩) (⟨1, 0, 0⟩) q18 rfl
                           have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨20, 0, 10⟩) (⟨0, 20, 10⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q11) rfl
                           have q62 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 20, 10⟩ q11)
                           have q63 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q60 q61 q62
                           have q64 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q45 q63 q59
                           have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨11, 0, 19⟩) (⟨0, 11, 19⟩) q18 rfl
                           have q66 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨20, 0, 10⟩) (⟨11, 0, 19⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q5 q11) rfl
                           have q67 := @RankCircuits.Cash.Proof.aj ℝ q5 (RankCircuits.Cash.Proof.leaf ⟨0, 11, 19⟩ RankCircuits.Cash.Proof.eps) q12
                           have q68 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q65 q66 q67
                           have q69 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q27 q68 (RankCircuits.Cash.L.negD _ _ _ q44 q64)
                           have q70 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩)
                             (⟨0, 2, 0⟩) rfl
                           let q71 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q12) 1 RankCircuits.Cash.Proof.eps)
                           have q72 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q70 (@RankCircuits.Cash.Proof.azr ℝ q5 q71)
                           have q73 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)
                             (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q74 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨1, 0, 0⟩)
                             (⟨0, 1, 0⟩) rfl
                           have q75 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q73 q74 q43
                           have q76 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q75 (@RankCircuits.Cash.Proof.azr ℝ q5 q71)
                           have q77 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.node q71 (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                             (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre
                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨11, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)) (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre
                             (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf ⟨5, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps))))
                           have q79 := fun (q10 : RankCircuits.Cash.L.D q12 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q13 q35 q37 q76 _ _ _ _ q10 q40 q69 q77 (@Eq.refl Bool true)
                           have q80 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (width r i)
                           have q81 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q80
                           have q83 := fun (q4 : RankCircuits.Cash.L.D q7 2) => RankCircuits.Cash.L.Product.conflict _ _ _ q9 _ 5 _ (RankCircuits.Cash.L.refute _ _ q79) (RankCircuits.Cash.L.packD _ _ q81) q4 rfl
                           let q85 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
                           let q86 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q85
                           have q87 := And.left (@RankCircuits.Cash.Rules.inv_rule ℝ q5 q3)
                           let q91 := RankCircuits.Cash.Proof.pre q3⁻¹ 1 RankCircuits.Cash.Proof.eps
                           let q92 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q91
                           have q94 := RankCircuits.Cash.Proof.preL q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ q5 q91)
                           have q95 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q94 rfl
                           have q96 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2) (@RankCircuits.Cash.Proof.normAtom ℝ q5 (q3⁻¹)) q95
                           have q97 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q5 q2 q3) q96
                           let q98 := RankCircuits.Cash.Proof.pre q2 1 q91
                           have q99 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q98 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q100 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) (RankCircuits.Cash.Proof.normNeg _ _ _ q97 q99) (@RankCircuits.Cash.Proof.azl ℝ _ _)
                           have q102 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q98 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q106 := @RankCircuits.Cash.Rules.natNonneg ℝ q5 (ticket r i s k)
                           have q107 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q2)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q106
                           have q114 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q85 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           have q115 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q114
                           let q116 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q85
                           have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q5) q115 (@RankCircuits.Cash.Proof.azl ℝ q5 q116)
                           have q122 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ q3 q7 q116 _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ _ q12 _ q7
                             (@RankCircuits.Cash.Proof.normAtom ℝ q5 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ _ _) q9) q115 (@RankCircuits.Cash.Proof.ajs ℝ _ q7 q116)) (@divby_rule p r i)
                           have q123 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q85 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q124 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                           let q125 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q6
                           have q126 := @RankCircuits.Cash.Proof.both ℝ _ q116 q7 q86 q125 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q123 q124 q43
                           have q127 := RankCircuits.Cash.L.negD _ _ 4 q126 (RankCircuits.Cash.L.packD _ _ q122)
                           have q128 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 q6 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           have q129 := @RankCircuits.Cash.Proof.both ℝ _ q86 q125 q116 q7 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q114 q128 q43
                           have q130 := @RankCircuits.Cash.L.linkAtom ℝ q5 RankCircuits.Cash.L.Rules.realLaw q7
                           have q131 := @RankCircuits.Cash.Proof.normAtom ℝ q5 (Real.log q3)
                           have q132 := RankCircuits.Cash.L.linkGiven _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q5 q3) q131
                           have q133 := @RankCircuits.Cash.Proof.left0 ℝ _ q116 q7 q86 RankCircuits.Cash.Proof.z q7 q123 (@RankCircuits.Cash.Proof.azl ℝ q5 q7)
                           have q134 := @RankCircuits.Cash.Proof.cLeaf ℝ q5 (RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                           let q135 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q7) 1 RankCircuits.Cash.Proof.eps)
                           have q136 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q134 (@RankCircuits.Cash.Proof.azr ℝ q5 q135)
                           have q137 := @RankCircuits.Cash.L.topD ℝ q5 (RankCircuits.Cash.Proof.node q135 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ (RankCircuits.Cash.Proof.pre (Real.log q3) 1 RankCircuits.Cash.Proof.eps)))
                           have q139 := fun (q1 : ¬0 ≤ q2 / q3) => have q101 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q100 (@RankCircuits.Cash.Proof.negLE ℝ _ _ _ q1) :);
                             have q103 := (RankCircuits.Cash.L.negD _ _ 1 q102 (RankCircuits.Cash.L.packD _ _ q101) :); have q105 := (fun (q93 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩
                             (RankCircuits.Cash.Proof.pre q2 1 RankCircuits.Cash.Proof.eps)) 4) => RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ 2 q93 (@RankCircuits.Cash.L.topD ℝ q5 q92) q103 (@Eq.refl Bool true) :);
                             have q108 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q105) (RankCircuits.Cash.L.packD _ _ q107) :); have q110 := (fun (q90 : RankCircuits.Cash.L.D q92 5) =>
                             RankCircuits.Cash.L.Product.conflict _ _ _ q95 _ _ 2 q108 q90 q103 (@Eq.refl Bool true) :); have q112 := (fun (q88 : 0 ≤ q3⁻¹) =>
                             have q89 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                             (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q43) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q88 :); have q111 := (RankCircuits.Cash.L.intersect _ 5 _
                             (RankCircuits.Cash.L.packD _ _ q89) (RankCircuits.Cash.L.refute _ _ q110) :); (RankCircuits.Cash.L.botD _ q111 :) :); have q121 := (fun (q84 : RankCircuits.Cash.L.D q86 5) => have q120 := (fun (q113 : q3 < 0) =>
                             have q118 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q117 q113 :); have q119 := (RankCircuits.Cash.L.intersect _ 1 6 (RankCircuits.Cash.L.packD _ _ q118)
                             (RankCircuits.Cash.L.negD _ _ _ q114 q84) :); (RankCircuits.Cash.L.botD _ q119 :) :); (Or.elim q87 q112 q120 :) :);
                             (RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q130 q132 q133 q136 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q83) (RankCircuits.Cash.L.refute _ _ q121) (RankCircuits.Cash.L.negD _ _ 4 q129 q127) q137
                                (@Eq.refl Bool true) :)
                           exact Classical.byContradiction q139)),Nat.lt_floor_add_one _⟩

set_option maxHeartbeats 4000000 in
theorem track (hs : s < r.width i) (k) :
    |r.rate * (r.send i s k).val - k.val| ≤ 2 := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < r.width i by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                                             have q3 := @RankCircuits.Cash.Proof.epsL ℝ q2 RankCircuits.Cash.Proof.eps
                                                             have q4 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 250 250 q3
                                                             have q5 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q4 rfl
                                                             have q7 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 125 125 q3
                                                             have q8 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q7 rfl
                                                             have q10 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 124 1 q3
                                                             have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q10 rfl
                                                             have q13 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 62 62 q3
                                                             have q14 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q13 rfl
                                                             have q16 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 31 31 q3
                                                             have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q16 rfl
                                                             have q19 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 30 1 q3
                                                             have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q19 rfl
                                                             have q22 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 15 15 q3
                                                             have q23 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q22 rfl
                                                             have q25 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 14 1 q3
                                                             have q26 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q25 rfl
                                                             have q28 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 7 7 q3
                                                             have q29 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q28 rfl
                                                             have q31 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 6 1 q3
                                                             have q32 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                                                             have q34 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 3 3 q3
                                                             have q35 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q34 rfl
                                                             have q37 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 2 1 q3
                                                             have q38 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q37 rfl
                                                             have q40 := RankCircuits.Cash.Proof.preB (Stage.N p) _ _ _ 1 1 q3
                                                             have q41 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q40 rfl
                                                             let q43 := RankCircuits.Cash.Proof.pre (Stage.N p) 1 RankCircuits.Cash.Proof.eps
                                                             let q44 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q43
                                                             have q45 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q44
                                                             let q47 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast p.n) 1 RankCircuits.Cash.Proof.eps
                                                             let q48 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47
                                                             have q49 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q48
                                                             have q50 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q51 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨16, 0, 0⟩) rfl
                                                             have q52 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨2, 0, 0⟩) rfl
                                                             have q53 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨2, 0, 0⟩) (⟨32, 0, 0⟩) q3 rfl
                                                             have q54 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨4, 0, 0⟩) (⟨1, 0, 0⟩) (⟨5, 0, 0⟩) rfl
                                                             have q55 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨4, 0, 0⟩) rfl
                                                             have q56 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (⟨16, 0, 0⟩) q3 rfl
                                                             have q57 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) rfl
                                                             have q58 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                               (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) (@RankCircuits.Cash.L.assemble ℝ _ _ _ _ _ _ _ _ q50 q50 q52 q52 (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ q3 rfl)
                                                               (@RankCircuits.Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) q55 q55 q56 q57
                                                             have q59 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q58 q50 q51 q52 q53 q54
                                                             have q60 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨32, 0, 0⟩) rfl
                                                             have q61 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) (⟨1024, 0, 0⟩) q3 rfl
                                                             have q62 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨5, 0, 0⟩) (⟨5, 0, 0⟩) (⟨10, 0, 0⟩) rfl
                                                             have q63 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q59 q59 q60 q60 q61 q62
                                                             have q64 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1024, 0, 0⟩) rfl
                                                             have q65 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1048576, 0, 0⟩) q3 rfl
                                                             have q66 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (⟨20, 0, 0⟩) rfl
                                                             have q67 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q63 q63 q64 q64 q65 q66
                                                             have q68 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1048576, 0, 0⟩) rfl
                                                             have q69 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1048576, 0, 0⟩) (⟨1048576, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                             have q70 := @RankCircuits.Cash.Proof.aLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨20, 0, 0⟩) (⟨20, 0, 0⟩) (⟨40, 0, 0⟩) rfl
                                                             have q71 := RankCircuits.Cash.L.assemble _ _ _ _ _ _ q67 q67 q68 q68 q69 q70
                                                             have q72 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨0, 1099511627776, 0⟩) (⟨1099511627776, 0, 0⟩) rfl
                                                             have q73 := @RankCircuits.Cash.Proof.left0 ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48 (RankCircuits.Cash.Proof.leaf
                                                               ⟨1099511627776, 0, 0⟩ RankCircuits.Cash.Proof.eps) RankCircuits.Cash.Proof.z q48 q72 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                                             have q74 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1099511627776, 0, 0⟩) rfl
                                                             have q75 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨1099511627776, 0, 0⟩) q3 rfl
                                                             have q76 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 0⟩) rfl
                                                             have q77 := RankCircuits.Cash.L.posScaleD _ _ _ 1 q74 q75 (RankCircuits.Cash.L.packD _ _ q76)
                                                             have q78 := @RankCircuits.Cash.Proof.hpos ℝ q2 (⟨1, 0, 1099511627775⟩) rfl
                                                             have q79 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast p.n)
                                                             have q80 := RankCircuits.Cash.Proof.normPowOne _ _ (@RankCircuits.Cash.Proof.normNat ℝ q2 2)
                                                             have q81 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) q3 rfl
                                                             have q82 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q80 q81
                                                             have q83 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q82 q56
                                                             have q84 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q83 (@RankCircuits.Cash.Proof.normNat ℝ q2 2) q53
                                                             have q85 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q84 q61
                                                             have q86 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q85 q65
                                                             have q87 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q86 q69
                                                             have q88 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) rfl
                                                             have q89 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps)
                                                             have q90 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q87 q88) q89
                                                             have q91 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q90 (Stage.lower p)
                                                             have q92 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q93 := @RankCircuits.Cash.Proof.azl ℝ q2 RankCircuits.Cash.Proof.z
                                                             have q94 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q72 q92 q93
                                                             have q95 := RankCircuits.Cash.L.negD _ _ 5 q94 (RankCircuits.Cash.L.packD _ _ q91)
                                                             have q96 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1099511627776, 0, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨1, 0, 0⟩) q3 rfl
                                                             have q97 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1099511627775⟩) (⟨0, 1, 1099511627775⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                             have q98 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q96 q97 (@RankCircuits.Cash.Proof.aj ℝ _ _ _)
                                                             have q99 := RankCircuits.Cash.L.posScaleD _ _ _ 6 q78 q98 q95
                                                             have q100 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 1099511627775⟩) (⟨1, 0, 1099511627775⟩) rfl
                                                             have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q100 q101 q93
                                                             have q103 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1099511627776, 0, 0⟩) (⟨0, 1099511627776, 0⟩) q3 rfl
                                                             have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 1099511627775⟩) (⟨1099511627776, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q2 q47) rfl
                                                             have q105 := @RankCircuits.Cash.Proof.aj ℝ q2 (RankCircuits.Cash.Proof.leaf ⟨0, 1099511627776, 0⟩ RankCircuits.Cash.Proof.eps) q48
                                                             have q106 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q103 q104 q105
                                                             have q107 := RankCircuits.Cash.L.posScaleD _ _ _ 5 q74 q106 (RankCircuits.Cash.L.negD _ _ _ q102 q99)
                                                             have q108 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg (RankCircuits.Cash.Proof.leaf
                                                               ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps) (⟨0, 40, 0⟩) (⟨40, 0, 0⟩) rfl
                                                             let q109 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q48) 1 RankCircuits.Cash.Proof.eps)
                                                             have q110 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q108 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                             have q111 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 40, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg
                                                               (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ RankCircuits.Cash.Proof.eps)) 1 RankCircuits.Cash.Proof.eps)))
                                                             have q113 := fun (q46 : RankCircuits.Cash.L.D q48 (nat_lit 6)) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q71 q73 q110 _ _ _ _ q46 q77 q107 q111 (@Eq.refl Bool true)
                                                             have q114 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Stage.N p)
                                                             have q115 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q116 := @RankCircuits.Cash.Proof.ajs ℝ q2 q48 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q43)
                                                             have q117 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q79 (RankCircuits.Cash.Proof.normNeg _ _ _ q114 q115) q116
                                                             have q118 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q117 (Stage.cast_N p)
                                                             have q119 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q43 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q120 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q119 q92 q93
                                                             have q121 := RankCircuits.Cash.L.negD _ _ 4 q120 (RankCircuits.Cash.L.packD _ _ q118)
                                                             have q122 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q47 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q123 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q115 q122 q93
                                                             have q124 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q119 (@RankCircuits.Cash.Proof.azl ℝ q2 q48)
                                                             let q125 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q44) 1 RankCircuits.Cash.Proof.eps
                                                             have q126 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q125 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q127 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.azr ℝ q2 q109)
                                                             have q128 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q109 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q125))
                                                             have q130 := fun (q42 : RankCircuits.Cash.L.D q44 6) => RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q49 q45 q124 q127 _ _ 4 _ (RankCircuits.Cash.L.refute _ _ q113) q42
                                                               (RankCircuits.Cash.L.negD _ _ 4 q123 q121) q128 (@Eq.refl Bool true)
                                                             have q132 := fun (q39 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 2 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q41 _ _ _ (RankCircuits.Cash.L.refute _ _ q130) (RankCircuits.Cash.L.refute _ _ q130) q39 rfl
                                                             have q134 := fun (q36 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 3 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q38 _ _ _ (RankCircuits.Cash.L.refute _ _ q132) (RankCircuits.Cash.L.refute _ _ q130) q36 rfl
                                                             have q136 := fun (q33 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 6 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q35 _ _ _ (RankCircuits.Cash.L.refute _ _ q134) (RankCircuits.Cash.L.refute _ _ q134) q33 rfl
                                                             have q138 := fun (q30 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 7 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q32 _ _ _ (RankCircuits.Cash.L.refute _ _ q136) (RankCircuits.Cash.L.refute _ _ q130) q30 rfl
                                                             have q140 := fun (q27 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 14 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q29 _ _ _ (RankCircuits.Cash.L.refute _ _ q138) (RankCircuits.Cash.L.refute _ _ q138) q27 rfl
                                                             have q142 := fun (q24 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 15 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q26 _ _ _ (RankCircuits.Cash.L.refute _ _ q140) (RankCircuits.Cash.L.refute _ _ q130) q24 rfl
                                                             have q144 := fun (q21 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 30 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q23 _ _ _ (RankCircuits.Cash.L.refute _ _ q142) (RankCircuits.Cash.L.refute _ _ q142) q21 rfl
                                                             have q146 := fun (q18 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 31 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q20 _ _ _ (RankCircuits.Cash.L.refute _ _ q144) (RankCircuits.Cash.L.refute _ _ q130) q18 rfl
                                                             have q148 := fun (q15 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 62 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q17 _ _ _ (RankCircuits.Cash.L.refute _ _ q146) (RankCircuits.Cash.L.refute _ _ q146) q15 rfl
                                                             have q150 := fun (q12 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 124 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q14 _ _ _ (RankCircuits.Cash.L.refute _ _ q148) (RankCircuits.Cash.L.refute _ _ q148) q12 rfl
                                                             have q152 := fun (q9 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 125 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q11 _ _ _ (RankCircuits.Cash.L.refute _ _ q150) (RankCircuits.Cash.L.refute _ _ q130) q9 rfl
                                                             have q154 := fun (q6 : RankCircuits.Cash.L.D (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 250 RankCircuits.Cash.Proof.eps)) 6) =>
                                                               RankCircuits.Cash.L.Product.conflict _ _ _ q8 _ _ _ (RankCircuits.Cash.L.refute _ _ q152) (RankCircuits.Cash.L.refute _ _ q152) q6 rfl
                                                             let q156 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (Stage.N p) 500 RankCircuits.Cash.Proof.eps)
                                                             have q157 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q156
                                                             let q159 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Stage.A p)) 1 RankCircuits.Cash.Proof.eps
                                                             let q160 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q159
                                                             have q161 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q160
                                                             have q162 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (width r i)
                                                             have q163 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
                                                               (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ _) q93) (@RankCircuits.Cash.Proof.azr ℝ _ _)) q162
                                                             let q164 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (width r i)) 1 RankCircuits.Cash.Proof.eps
                                                             have q165 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q166 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (width r i))
                                                             have q167 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q164 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q168 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q164
                                                             have q169 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) (RankCircuits.Cash.Proof.normNeg _ _ _ q166 q167)
                                                               (@RankCircuits.Cash.Proof.azl ℝ q2 q168)
                                                             have q173 := @RankCircuits.Cash.Proof.normAtom ℝ q2 (Nat.cast (Stage.A p))
                                                             have q174 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             let q175 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q164
                                                             have q176 := @RankCircuits.Cash.Proof.ajs ℝ q2 q175 (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q159)
                                                             have q177 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q166 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) q176
                                                             have q178 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q177 (And.left (@width_rule p r i))
                                                             have q179 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q159 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             have q180 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q179 q167 q93
                                                             have q181 := RankCircuits.Cash.L.negD _ _ 5 q180 (RankCircuits.Cash.L.packD _ _ q178)
                                                             have q182 := @RankCircuits.Cash.L.linkAtom ℝ q2 RankCircuits.Cash.L.Rules.realLaw q175
                                                             have q183 := @RankCircuits.Cash.Proof.left1 ℝ _ q160 q168 q175 RankCircuits.Cash.Proof.z q160 q165 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                                             let q184 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q175) 1 RankCircuits.Cash.Proof.eps
                                                             have q185 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q186 := RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q160) 1 RankCircuits.Cash.Proof.eps
                                                             let q187 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q186
                                                             have q188 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ q185 (@RankCircuits.Cash.Proof.azl ℝ q2 q187)
                                                             have q189 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q184 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                                             have q190 := @RankCircuits.Cash.Proof.cLeaf ℝ q2 q186 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                                             let q191 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q184
                                                             let q192 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q186
                                                             have q193 := @RankCircuits.Cash.Proof.both ℝ _ q191 q192 (RankCircuits.Cash.Proof.leaf
                                                               ⟨0, 1, 0⟩ q184) q187 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q189 q190 q93
                                                             have q194 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q191 q192)
                                                             have q197 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q2) q93
                                                             have q198 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q173 q197 (@RankCircuits.Cash.Proof.azr ℝ q2 q160)
                                                             have q199 := @RankCircuits.Cash.Rules.natNonneg ℝ q2 (Stage.A p)
                                                             have q200 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q198 q199
                                                             have q201 := @RankCircuits.Cash.L.packD ℝ _ q160 RankCircuits.Cash.Proof.Kind.ge q200
                                                             have q203 := RankCircuits.Cash.Proof.powDouble _ _ _ _ (RankCircuits.Cash.Proof.normPowOne _ _ q114) q41
                                                             have q204 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q203 q114 q38
                                                             have q205 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q204 q35
                                                             have q206 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q205 q114 q32
                                                             have q207 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q206 q29
                                                             have q208 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q207 q114 q26
                                                             have q209 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q208 q23
                                                             have q210 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q209 q114 q20
                                                             have q211 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q210 q17
                                                             have q212 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q211 q14
                                                             have q213 := RankCircuits.Cash.Proof.powSucc _ _ _ _ _ q212 q114 q11
                                                             have q214 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q213 q8
                                                             have q215 := RankCircuits.Cash.Proof.powDouble _ _ _ _ q214 q5
                                                             have q216 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q215 (RankCircuits.Cash.Proof.normNeg _ _ _ q173 q174) (@RankCircuits.Cash.Proof.aj ℝ _ q156 _)
                                                             have q217 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q216 (Stage.cast_A p)
                                                             have q218 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q179 (@RankCircuits.Cash.Proof.azr ℝ q2 q156)
                                                             let q219 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ (RankCircuits.Cash.Proof.pre (RankCircuits.Cash.L.Lg q156) 1 RankCircuits.Cash.Proof.eps)
                                                             have q220 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q190 (@RankCircuits.Cash.Proof.azr ℝ q2 q219)
                                                             have q221 := @RankCircuits.Cash.L.topD ℝ q2 (RankCircuits.Cash.Proof.node q219 q192)
                                                             have q225 := fun (q1 : @Not (@LT.lt ℝ _ 0 (Nat.cast (width r i)))) => have q170 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q169
                                                               (RankCircuits.Cash.Proof.negLT _ _ _ q1) :); have q171 := (RankCircuits.Cash.L.negD _ _ 5 q165 (RankCircuits.Cash.L.packD _ _ q170) :);
                                                               have q172 := (RankCircuits.Cash.L.intersect _ 5 6 (RankCircuits.Cash.L.packD _ _ q163) q171 :); have q196 := (fun (q158 : RankCircuits.Cash.L.D q160 (nat_lit 1)) =>
                                                               RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q161 q182 q183 q188 _ _ 6 7 q158 q172 q181 (RankCircuits.Cash.L.negD _ _ _ q193 q194) (@Eq.refl Bool true) :);
                                                               have q202 := (RankCircuits.Cash.L.intersect _ _ 5 (RankCircuits.Cash.L.refute _ _ q196) q201 :); have q223 := (fun (q155 : RankCircuits.Cash.L.D q156 3) =>
                                                               RankCircuits.Cash.L.OrderBox.conflict _ _ _ _ _ _ q157 q161 q218 q220 _ _ 4 _ q155 q202 (RankCircuits.Cash.L.packD _ _ q217) q221 (@Eq.refl Bool true) :);
                                                               (RankCircuits.Cash.L.Product.conflict _ _ _ q5 _ _ _ (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q154) (RankCircuits.Cash.L.refute _ _ q223) rfl :)
                                                             exact Classical.byContradiction q225))
  rw [←abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r.width i)), ←abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (r.width i))]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (send r i s k).val
   let q3 : ℝ := Nat.cast (width r i)
   let q4 := (rate r * q2 - Nat.cast k.val) * q3
   let q5 := |q4|
   have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q7 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 9)
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q10 := @RankCircuits.Cash.Proof.epsL ℝ q7 RankCircuits.Cash.Proof.eps
   have q11 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 9⟩) (⟨1, 0, 0⟩) q10 rfl
   have q12 := RankCircuits.Cash.Proof.invConst _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 10) q11
   have q13 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 0⟩) (⟨1, 0, 9⟩) (⟨11, 0, 9⟩) q10 rfl
   have q14 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ q7 11) q12 q13
   have q15 := Eq.trans (@RankCircuits.Cash.Rules.div_rule ℝ q7 11 10) q14
   let q16 := RankCircuits.Cash.Proof.pre q3 1 RankCircuits.Cash.Proof.eps
   have q17 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨11, 0, 9⟩) (⟨1, 0, 0⟩) (⟨11, 0, 9⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q16) rfl
   have q18 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q15 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q17
   have q19 := @RankCircuits.Cash.Proof.epsR ℝ q7 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
   have q20 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (RankCircuits.Cash.Proof.preR q3 _ _ _ 1 q19) rfl
   have q21 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q20
   let q22 := RankCircuits.Cash.Proof.pre q3 1 (RankCircuits.Cash.Proof.pre (rate r) 1 RankCircuits.Cash.Proof.eps)
   have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q24 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q18 (RankCircuits.Cash.Proof.normNeg _ _ _ q21 q23) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q25 := @IsOrderedRing.toMulPosMono _ _ _ Real.instIsOrderedRing
   have q26 := @Nat.cast_nonneg _ _ _ Real.instIsOrderedRing (width r i)
   have q27 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q25 (And.right (@rate_rule p r)) q26
   have q28 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q24 q27
   have q29 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨1, 0, 0⟩) rfl
   have q30 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨9, 0, 9⟩) rfl
   have q31 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (⟨9, 0, 9⟩) q10 rfl
   have q32 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q30 q31
   have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 RankCircuits.Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q34 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast s) 1 RankCircuits.Cash.Proof.eps
   have q35 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q34 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q36 := @RankCircuits.Cash.Proof.azl ℝ q7 RankCircuits.Cash.Proof.z
   have q37 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q33 q35 q36
   have q38 := RankCircuits.Cash.Proof.normNeg (RankCircuits.Cash.Proof.node (Nat.cast s) RankCircuits.Cash.Proof.eps) _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _)
     (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q37
   let q39 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q34
   have q40 := @RankCircuits.Cash.Proof.ajs ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ RankCircuits.Cash.Proof.eps) q39)
   have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q38 q40
   have q42 := @RankCircuits.Cash.Proof.sendGap ℝ q7 ℕ (RankCircuits.Cash.embeddingNat ℝ) s (width r i) rfl hs
   have q43 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨9, 0, 9⟩) (⟨9, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q16) rfl
   have q44 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) q10 rfl
   have q45 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨9, 0, 9⟩) (⟨0, 9, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q34) rfl
   have q46 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ q34)
   have q47 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q44 q45 q46
   have q48 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨9, 0, 9⟩ q16)
   have q49 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q47 q43 q48
   have q50 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) q30 q49
   have q51 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q16 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q52 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normMul ℝ _ _ q3 _ _ _ (@RankCircuits.Cash.Proof.normNat ℝ _ 2) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) (@RankCircuits.Cash.Proof.mLeaf ℝ _ _ q16 q16 _ _ _
     (@RankCircuits.Cash.Proof.epsL ℝ q7 q16) rfl)) q51
   let q53 := RankCircuits.Cash.Proof.pre q5 (nat_lit 1) RankCircuits.Cash.Proof.eps
   let q54 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q53
   let q55 := RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q16
   have q56 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q52 (@RankCircuits.Cash.Proof.aj ℝ q7 q54 q55)
   let q59 := |q4|
   have q60 := @RankCircuits.Cash.Proof.preR _ q7 q2 _ _ _ 1 q19
   have q61 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q60 rfl
   have q62 := @RankCircuits.Cash.Proof.normMul _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 (rate r)) (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q61
   have q63 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast k.val)
   let q64 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast k.val) (nat_lit 1) RankCircuits.Cash.Proof.eps
   have q65 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q64 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q66 := @RankCircuits.Cash.Proof.normNeg _ q7 _ _ _ q63 q65
   let q67 := RankCircuits.Cash.Proof.pre q2 (nat_lit 1) (RankCircuits.Cash.Proof.pre (rate r) (nat_lit 1) RankCircuits.Cash.Proof.eps)
   have q68 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q67) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q64)
   have q69 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q62 q66 q68
   have q70 := @RankCircuits.Cash.Proof.preR ℝ q7 q3 q67 RankCircuits.Cash.Proof.eps q67 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q67)
   have q71 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 (@Eq.refl Bool true)
   have q72 := @RankCircuits.Cash.Proof.preR _ q7 q3 _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q7 q64)
   have q73 := @RankCircuits.Cash.Proof.mLeaf _ q7 _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q72 rfl
   let q74 := RankCircuits.Cash.Proof.pre q3 (nat_lit 1) q67
   let q75 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q74
   let q76 := RankCircuits.Cash.Proof.pre q3 (nat_lit 1) q64
   let q77 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q76
   have q78 := @RankCircuits.Cash.Proof.mulL _ q7 _ _ _ _ _ _ q71 q73 (@RankCircuits.Cash.Proof.aj ℝ q7 q75 q77)
   have q79 := @RankCircuits.Cash.Proof.normMul _ q7 _ _ _ _ _ q69 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) q78
   have q80 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q53 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q81 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q53
   have q82 := @RankCircuits.Cash.Proof.normNeg ℝ q7 q5 q54 q81 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q5) q80
   let q83 := RankCircuits.Cash.Proof.node q81 q77
   have q84 := @RankCircuits.Cash.Proof.left1 _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q77 q81) (@RankCircuits.Cash.Proof.aj ℝ q7 q75 q83)
   have q85 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q79 q82 q84
   have q87 := fun (q58 : q59 = q4) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q85 q58
   let q89 := -q4
   have q90 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q74 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q91 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q76 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q92 := RankCircuits.Cash.Proof.leaf { p := nat_lit 0, n := nat_lit 1, d := nat_lit 0 } q74
   let q93 := RankCircuits.Cash.Proof.leaf { p := nat_lit 1, n := nat_lit 0, d := nat_lit 0 } q76
   have q94 := @RankCircuits.Cash.Proof.both ℝ q7 q75 q77 q92 q93 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q90 q91 q36
   have q95 := @RankCircuits.Cash.Proof.normNeg _ q7 _ _ _ q79 q94
   have q96 := @RankCircuits.Cash.Proof.aj ℝ q7 q92 (RankCircuits.Cash.Proof.node q81 q93)
   have q97 := @RankCircuits.Cash.Proof.left1 _ q7 _ _ _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ q7 q93 q81) q96
   have q98 := @RankCircuits.Cash.Proof.normSub _ q7 _ _ _ _ _ q95 q82 q97
   have q100 := fun (q88 : q59 = q89) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q98 q88
   have q101 := @And.right (0 ≤ q59) (q4 ≤ q59 ∧ q89 ≤ q59 ∧ (q59 = q4 ∨ q59 = q89)) (@RankCircuits.Cash.Rules.abs_rule ℝ q7 q4)
   have q103 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨2, 0, 0⟩) rfl
   have q104 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q10 rfl
   have q105 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q29 q103 q104
   have q106 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q16) rfl
   have q107 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) q10 rfl
   have q108 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q34) rfl
   have q109 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q34)
   have q110 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q107 q108 q109
   have q111 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ q34)) (RankCircuits.Cash.Proof.leaf ⟨2, 0, 0⟩ q16)
   have q112 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q110 q106 q111
   have q113 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ (RankCircuits.Cash.Proof.certify _ _ _ _ q41 q42) q103 q112
   have q114 := @RankCircuits.Cash.Rules.castNatAdd ℝ q7 (k.val * width r i) s
   have q115 := @RankCircuits.Cash.Rules.castNatMul ℝ q7 k.val (width r i)
   have q116 := Eq.trans q115 (@RankCircuits.Cash.Proof.normMul ℝ _ _ q3 _ _ q93 q63 (@RankCircuits.Cash.Proof.normAtom ℝ q7 q3) (@RankCircuits.Cash.Proof.mLeaf ℝ _ q64 q16 q76 _ _ _ q72 (@Eq.refl Bool true)))
   have q117 := @RankCircuits.Cash.Proof.normAtom ℝ q7 (Nat.cast s)
   have q118 := @RankCircuits.Cash.Proof.ajs ℝ q7 q93 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q119 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ q116 q117 q118
   have q120 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.preR ℝ _ q3 _ _ q67 1 (@RankCircuits.Cash.Proof.preL ℝ _ q2 _ _ _ 1 (@RankCircuits.Cash.Proof.epsL ℝ _ _))) rfl
   have q121 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) q21 q120
   have q122 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q114 q119) (RankCircuits.Cash.Proof.normNeg _ _ _ q121 q90) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q93 q92 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q92)
     (@RankCircuits.Cash.Proof.aj ℝ _ _ q93))
   have q123 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q122 (And.left (send_range _ hs k))
   have q125 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q34 (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q126 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q125 (@RankCircuits.Cash.Proof.aj ℝ q7 q39 q92)
   let q127 := RankCircuits.Cash.Proof.node q39 q92
   let q128 := RankCircuits.Cash.Proof.node q54 q93
   have q129 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q126 (@RankCircuits.Cash.Proof.aj ℝ q7 q127 q128)
   have q130 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 2, 0⟩ RankCircuits.Cash.Proof.eps) (RankCircuits.Cash.Proof.node q127 q128)
   have q131 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q129 q130
   have q132 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q131 q51 (@RankCircuits.Cash.Proof.azr ℝ _ _)
   have q135 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normZero ℝ q7) q36
   have q136 := @RankCircuits.Cash.Proof.azr ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q34)
   have q137 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q117 q135 q136
   have q138 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q137 (@RankCircuits.Cash.Rules.natNonneg ℝ q7 s)
   have q140 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q53 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q141 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q140 q91 q36
   have q142 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q90 q141 q36
   have q146 := RankCircuits.Cash.Proof.normAdd _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q7 q2) (@RankCircuits.Cash.Proof.normOne ℝ q7) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)
   have q147 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q7 q22) rfl
   have q148 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q147 q120 (@RankCircuits.Cash.Proof.ajs ℝ _ _ q75)
   have q149 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q146 q21 q148
   have q150 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q149 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ _ _ (Eq.trans q114 q119) (@RankCircuits.Cash.Proof.both ℝ _ _ q93 q39 q77 _ _ _ q35 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q76 _ _
     (@Eq.refl Bool true)) q36)) (@RankCircuits.Cash.Proof.both ℝ _ q75 _ q39 q77 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q75 q39) (@RankCircuits.Cash.Proof.aj ℝ _ _ q77) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))
   have q151 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q150 (And.right (send_range _ hs k))
   have q152 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q74 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q153 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q152 (@RankCircuits.Cash.Proof.azr ℝ q7 q39)
   have q154 := @RankCircuits.Cash.Proof.cLeaf ℝ q7 q76 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q155 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22
   have q156 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q154 (@RankCircuits.Cash.Proof.azr ℝ q7 q155)
   have q157 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q156 (@RankCircuits.Cash.Proof.aj ℝ q7 q81 q155)
   have q158 := @RankCircuits.Cash.Proof.aj ℝ q7 q39 (RankCircuits.Cash.Proof.node q81 q155)
   have q159 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q153 q157 q158
   have q161 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ q39 _ q54 q155 _ (@RankCircuits.Cash.Proof.right0 ℝ _ q81 q155 q54 _ q155 q80 (@RankCircuits.Cash.Proof.azl ℝ _ q155))
     (@RankCircuits.Cash.Proof.aj ℝ _ q39 q155)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q55)
   have q163 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q16 (⟨9, 0, 9⟩) (⟨0, 2, 0⟩) (⟨0, 11, 9⟩) rfl
   have q164 := @RankCircuits.Cash.Proof.aLeaf ℝ q7 q34 (⟨0, 9, 9⟩) (⟨0, 1, 0⟩) (⟨0, 19, 9⟩) rfl
   have q165 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 19, 9⟩ q34) q155
   have q166 := RankCircuits.Cash.Proof.right0 _ _ _ _ _ q164 q165
   let q167 := RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 19, 9⟩ q34) q155
   have q168 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ RankCircuits.Cash.Proof.eps) q167
   have q169 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q166 q168
   have q170 := @RankCircuits.Cash.Proof.aj ℝ q7 (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨0, 9, 9⟩ RankCircuits.Cash.Proof.eps) q167) (RankCircuits.Cash.Proof.leaf ⟨0, 11, 9⟩ q16)
   have q171 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q169 q163 q170
   have q174 := @RankCircuits.Cash.Proof.hpos ℝ q7 (⟨19, 0, 9⟩) rfl
   have q175 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨19, 0, 9⟩) (⟨19, 0, 9⟩) (@RankCircuits.Cash.Proof.epsR ℝ q7 q34) rfl
   have q176 := RankCircuits.Cash.Proof.hmul _ _ _ _ _ q138 q174 q175
   have q179 := fun (q1 : ¬q5 ≤ 2 * q3) => have q57 := (RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q56 (RankCircuits.Cash.Proof.negLE _ _ _ q1) :); have q124 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q57 q123
     (@RankCircuits.Cash.Proof.left0 ℝ _ q54 q55 _ _ _ (@RankCircuits.Cash.Proof.right1 ℝ _ _ q93 q54 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q54 q93) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ q55)) :);
     have q133 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q113 q124 q132 :);
     have q134 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q105 q133 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.azl ℝ _ _)) :); have q139 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt _ _ _ _ q134 q138 (@RankCircuits.Cash.Proof.left0 ℝ _ q127 q128 _ q92 _
     (@RankCircuits.Cash.Proof.left0 ℝ _ q39 q92 _ _ q92 (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q92)) (@RankCircuits.Cash.Proof.aj ℝ _ q92 q128)) :); have q144 := (fun
     (q102 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q75 q83)) => have q143 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q102 q139 q142 :);
     (RankCircuits.Cash.Proof.hfalse q143 :) :); have q145 := (Or.resolve_left (Or.imp q87 q100 (And.right (And.right q101))) q144 :); have q160 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q145 q151 q159 :);
     have q162 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 q160 q161 :); have q172 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.gt _ _ _ q50 q162 q171 :);
     have q173 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.gt _ _ _ q32 q172 (@RankCircuits.Cash.Proof.right0 ℝ _ _ _ _ q167 _ (@RankCircuits.Cash.Proof.right0 ℝ _ _ q167 _ _ q167
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ _ _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q167)) (@RankCircuits.Cash.Proof.aj ℝ _ q167 _)) :);
     have q177 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.gt RankCircuits.Cash.Proof.Kind.ge _ _ _ q173 q176 (@RankCircuits.Cash.Proof.left0 ℝ _ q167 _ _ q155 _ (@RankCircuits.Cash.Proof.left0 ℝ _ _ q155 _ _ q155
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q34 _ _ (@Eq.refl Bool true)) (@RankCircuits.Cash.Proof.azl ℝ _ q155)) (@RankCircuits.Cash.Proof.aj ℝ _ q155 _)) :);
     have q178 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q28 q177 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q155 _ _ _ _ (@RankCircuits.Cash.Proof.cLeaf ℝ _ q22 _ _ (@Eq.refl Bool true))
     (@RankCircuits.Cash.Proof.cLeaf ℝ _ q16 _ _ (@Eq.refl Bool true)) q36) :); (RankCircuits.Cash.Proof.hfalse q178 :)
   exact Classical.byContradiction q179)

/-- Step is injective when including the emitted index. -/
theorem step_inj {v w} (hv : r.live i v) (hw : r.live i w)
    (send : r.send i v.1 k = r.send i w.1 l)
    (e : r.step i v k = r.step i w l) : v = w ∧ k = l := by
  obtain ⟨addr,dig⟩ := Turn.pair_inj e
  have eq : r.ticket i v.1 k = r.ticket i w.1 l := by
    apply Nat.ModEq.eq_of_abs_lt (m := r.buckets (r.width i)) dig
    have b : r.divby i ≤ (r.buckets (r.width i) : ℝ) := (r.buckets_range _).1
    have f := r.send_range hv.1 k
    rw [send] at f
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := ticket r i w.1 l
     let q3 := ticket r i v.1 k
     let q4 : ℤ := Nat.cast q2 - Nat.cast q3
     let q5 := |q4|
     let q6 := buckets r (width r i)
     let q8 : (RankCircuits.Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q9 : ℝ := Int.cast q4
     let q10 := |q9|
     have q11 := @RankCircuits.Cash.Rules.castIntSub ℝ q8 (Nat.cast q2) (Nat.cast q3)
     have q12 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast q2)
     have q13 := Eq.trans (@RankCircuits.Cash.Rules.castIntNat ℝ q8 q2) q12
     have q14 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast q3)
     have q15 := Eq.trans (@RankCircuits.Cash.Rules.castIntNat ℝ q8 q3) q14
     let q16 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q3) 1 RankCircuits.Cash.Proof.eps
     have q17 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q16 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q18 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q2) 1 RankCircuits.Cash.Proof.eps
     let q19 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q18
     let q20 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q16
     have q21 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q13 (RankCircuits.Cash.Proof.normNeg _ _ _ q15 q17) (@RankCircuits.Cash.Proof.aj ℝ q8 q19 q20)
     let q22 := RankCircuits.Cash.Proof.pre q10 1 RankCircuits.Cash.Proof.eps
     have q23 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q22 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q24 := RankCircuits.Cash.Proof.normNeg _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10) q23
     let q25 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q22
     let q26 := RankCircuits.Cash.Proof.node q19 q25
     have q27 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q19 q25) (@RankCircuits.Cash.Proof.aj ℝ q8 q26 q20)
     have q28 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ (Eq.trans q11 q21) q24 q27
     have q30 := fun (q7 : q10 = q9) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q28 q7
     have q32 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q18 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q33 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q16 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q34 := @RankCircuits.Cash.Proof.azl ℝ q8 RankCircuits.Cash.Proof.z
     have q35 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q33 q34
     have q36 := RankCircuits.Cash.Proof.normNeg _ _ _ (Eq.trans q11 q21) q35
     let q37 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q18
     let q38 := RankCircuits.Cash.Proof.node q37 q25
     let q39 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q16
     have q40 := RankCircuits.Cash.Proof.left0 _ _ _ _ _ (@RankCircuits.Cash.Proof.aj ℝ q8 q37 q25) (@RankCircuits.Cash.Proof.aj ℝ q8 q38 q39)
     have q41 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q36 q24 q40
     have q43 := fun (q31 : q10 = -q9) => RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.eq _ _ _ q41 q31
     have q44 := And.right (@RankCircuits.Cash.Rules.abs_rule ℝ q8 q9)
     have q46 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (divby r i)
     let q47 := RankCircuits.Cash.Proof.pre (divby r i) 1 RankCircuits.Cash.Proof.eps
     have q48 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (@RankCircuits.Cash.Proof.epsL ℝ q8 q47) rfl
     let q49 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast (Rise.send r i w.1 l).val) 1 RankCircuits.Cash.Proof.eps
     have q50 := RankCircuits.Cash.Proof.preR (divby r i) _ _ _ 1 (@RankCircuits.Cash.Proof.epsR ℝ q8 q49)
     have q51 := RankCircuits.Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q50 (@Eq.refl Bool true)
     let q52 := RankCircuits.Cash.Proof.pre (divby r i) 1 q49
     let q53 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q52
     have q54 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) q53
     have q55 := RankCircuits.Cash.Proof.mulL _ _ _ _ _ _ q48 q51 q54
     have q56 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ (@RankCircuits.Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.normAtom ℝ _ _) (@RankCircuits.Cash.Proof.normOne ℝ _) (@RankCircuits.Cash.Proof.ajs ℝ _ _ _)) q46 q55
     have q57 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q56 (RankCircuits.Cash.Proof.normNeg _ _ _ q12 q32) (@RankCircuits.Cash.Proof.left0 ℝ _ _ q53 q37 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ _ q37)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ q53))
     have q58 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ q57 (And.right (send_range _ (And.left hw) l))
     have q59 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q52 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q60 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast (Rise.send r i w.1 l).val)
     have q61 := RankCircuits.Cash.Proof.normMul _ _ _ _ _ q60 q46 q51
     let q62 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q52
     have q63 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q14 (RankCircuits.Cash.Proof.normNeg _ _ _ q61 q59) (@RankCircuits.Cash.Proof.ajs ℝ q8 q39 q62)
     have q64 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q63 (And.left f)
     have q65 := Eq.trans (@RankCircuits.Cash.Rules.castIntAbs ℝ q8 q4) (@RankCircuits.Cash.Proof.normAtom ℝ q8 q10)
     have q66 := @RankCircuits.Cash.Proof.normAtom ℝ q8 (Nat.cast q6)
     have q67 := Eq.trans (@RankCircuits.Cash.Rules.castIntNat ℝ q8 q6) q66
     let q68 : ℝ := RankCircuits.Cash.Proof.pre (Nat.cast q6) 1 RankCircuits.Cash.Proof.eps
     have q69 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q68 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q70 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68)
     have q71 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q65 (RankCircuits.Cash.Proof.normNeg _ _ _ q67 q69) q70
     have q75 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q76 := RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q68
     let q77 := RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q47
     have q78 := RankCircuits.Cash.Proof.normSub _ _ _ _ _ q66 (RankCircuits.Cash.Proof.normNeg _ _ _ q46 q75) (@RankCircuits.Cash.Proof.ajs ℝ q8 q76 q77)
     have q79 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ q78 b
     have q81 := @RankCircuits.Cash.Proof.right1 ℝ _ q19 q25 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) RankCircuits.Cash.Proof.z q19 q23 (@RankCircuits.Cash.Proof.azr ℝ q8 q19)
     have q82 := RankCircuits.Cash.Proof.right1 _ _ _ _ _ q81 (@RankCircuits.Cash.Proof.aj ℝ q8 q77 q19)
     have q83 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q68 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q84 := @RankCircuits.Cash.Proof.both ℝ _ (RankCircuits.Cash.Proof.leaf ⟨0, 1, 0⟩ q68) q39 q76 q20 RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z RankCircuits.Cash.Proof.z q83 q17 q34
     have q85 := RankCircuits.Cash.Proof.left1 _ _ _ _ _ q84 (@RankCircuits.Cash.Proof.azr ℝ q8 q62)
     have q86 := @RankCircuits.Cash.Proof.aj ℝ q8 (RankCircuits.Cash.Proof.node q77 q19) q62
     have q87 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q82 q85 q86
     have q92 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.ge _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ q19 q62 _ q12 (RankCircuits.Cash.Proof.normNeg _ _ _ q61 q59) (@RankCircuits.Cash.Proof.aj ℝ _ q19 q62))
       (And.left (send_range _ (And.left hw) l))
     have q93 := RankCircuits.Cash.Proof.certify RankCircuits.Cash.Proof.Kind.gt _ _ _ (@RankCircuits.Cash.Proof.normSub ℝ _ _ _ _ q20 _ q56 (@RankCircuits.Cash.Proof.normNeg ℝ _ _ q39 q20 q14 q17)
       (@RankCircuits.Cash.Proof.left1 ℝ _ _ q53 q20 _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q53 q20) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) (And.right f)
     have q94 := @RankCircuits.Cash.Proof.right0 ℝ _ q77 q38 (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q47) RankCircuits.Cash.Proof.z q38 q75 (@RankCircuits.Cash.Proof.azl ℝ q8 q38)
     have q95 := @RankCircuits.Cash.Proof.right1 ℝ _ q76 q39 q20 RankCircuits.Cash.Proof.z q76 q33 (@RankCircuits.Cash.Proof.azr ℝ q8 q76)
     have q96 := @RankCircuits.Cash.Proof.left1 ℝ _ q53 q20 (RankCircuits.Cash.Proof.node q76 q39) q76 (RankCircuits.Cash.Proof.node q53 q76) q95 (@RankCircuits.Cash.Proof.aj ℝ q8 q53 q76)
     have q97 := @RankCircuits.Cash.Proof.aj ℝ q8 q38 (RankCircuits.Cash.Proof.node q53 q76)
     have q98 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q94 q96 q97
     have q101 := @RankCircuits.Cash.Proof.cLeaf ℝ q8 q52 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q102 := RankCircuits.Cash.Proof.both _ _ _ _ _ _ _ q32 q101 q34
     have q106 := fun (q1 : ¬q5 < Nat.cast q6) => have q72 := (@RankCircuits.Cash.Proof.sendCmp ℝ q8 ℤ (RankCircuits.Cash.embeddingInt ℝ) RankCircuits.Cash.Proof.Kind.ge (Nat.cast q6) q5 (RankCircuits.Cash.Proof.negLT _ _ _ q1) :);
       have q73 := (@RankCircuits.Cash.Proof.certify ℝ _ RankCircuits.Cash.Proof.Kind.ge (Int.cast (Nat.cast q6)) (Int.cast q5) (RankCircuits.Cash.Proof.node (RankCircuits.Cash.Proof.leaf ⟨1, 0, 0⟩ q22) (RankCircuits.Cash.Proof.leaf
       ⟨0, 1, 0⟩ q68)) q71 q72 :); have q74 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q64 q73 (@RankCircuits.Cash.Proof.right1 ℝ _ _ _ _ _ _ (@RankCircuits.Cash.Proof.left1 ℝ _ q62 q39 _ _ _ (@RankCircuits.Cash.Proof.ajs ℝ _ q39 _)
       (@RankCircuits.Cash.Proof.aj ℝ _ q62 _)) (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q90 := (fun (q45 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq (RankCircuits.Cash.Proof.node q26 q20)) =>
       have q80 := (RankCircuits.Cash.Proof.hadd _ _ _ _ _ q79 q45 (@RankCircuits.Cash.Proof.both ℝ _ q77 q76 q26 q20 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q77 q26) (@RankCircuits.Cash.Proof.aj ℝ _ q76 q20)
       (@RankCircuits.Cash.Proof.aj ℝ _ _ _)) :); have q88 := (RankCircuits.Cash.Proof.hadd RankCircuits.Cash.Proof.Kind.ge RankCircuits.Cash.Proof.Kind.ge _ _ _ q74 q80 q87 :);
       have q89 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q58 q88 (@RankCircuits.Cash.Proof.both ℝ _ _ q53 _ q62 _ _ _ (@RankCircuits.Cash.Proof.both ℝ _ _ q37 q77 q19 _ _ _ q75
       (@RankCircuits.Cash.Proof.cLeaf ℝ _ q18 _ _ (@Eq.refl Bool true)) q34) q59 q34) :); (RankCircuits.Cash.Proof.hfalse q89 :) :); have q104 := (fun (q91 : RankCircuits.Cash.Proof.Holds RankCircuits.Cash.Proof.Kind.eq
       (RankCircuits.Cash.Proof.node q38 q39)) => have q99 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.ge _ _ _ q93 (@RankCircuits.Cash.Proof.hadd ℝ _ _ _ _ _ _ q79 q91
       (@RankCircuits.Cash.Proof.both ℝ _ q77 q76 q38 q39 _ _ _ (@RankCircuits.Cash.Proof.aj ℝ _ q77 q38) (@RankCircuits.Cash.Proof.aj ℝ _ q76 q39) (@RankCircuits.Cash.Proof.aj ℝ _ _ _))) q98 :);
       have q100 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q73 q99 (@RankCircuits.Cash.Proof.both ℝ _ _ _ q38 _ q37 q53 _ (@RankCircuits.Cash.Proof.right1 ℝ _ q37 q25 _ _ q37 q23
       (@RankCircuits.Cash.Proof.azr ℝ _ q37)) (@RankCircuits.Cash.Proof.right1 ℝ _ q53 q76 _ _ q53 q83 (@RankCircuits.Cash.Proof.azr ℝ _ q53)) (@RankCircuits.Cash.Proof.aj ℝ _ q37 q53)) :);
       have q103 := (RankCircuits.Cash.Proof.hadd _ RankCircuits.Cash.Proof.Kind.gt _ _ _ q92 q100 q102 :); (RankCircuits.Cash.Proof.hfalse q103 :) :); (Or.elim (Or.imp q30 q43 (And.right (And.right q44))) q90 q104 :)
     exact Classical.byContradiction q106)
  have a : v.1 = w.1 := by
    have := congrArg (· % r.width i) eq
    simpa [ticket, Nat.mod_eq_of_lt hv.1, Nat.mod_eq_of_lt hw.1] using this
  refine ⟨Prod.ext a addr, Fin.ext ?_⟩
  rw [ticket,ticket,a] at eq
  exact mul_right_cancel₀ (NeZero.ne _) (Nat.add_right_cancel eq)

end Rise
end OAI.NumberTheory.EllipticRank.Geo

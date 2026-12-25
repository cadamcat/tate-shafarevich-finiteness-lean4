-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Cash
public import OAI.NumberTheory.EllipticRank.Gate.Trip.Steady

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

set_option maxHeartbeats 4000000 in
/-- Kit for IPC. -/
theorem ready [WAPI] [PrismAPI] (h : t.toTheater.House) (m) : (q.trip m).Ready where
  weights _ := rfl
  works := t.works r
  forward := t.forward r
  active := t.active r (h.atSpace r)
  y_ht := (horn t r).ht.trans (t.pump_height r)
  leak_nn := leak_nn t
  cost s := (packet_ht r (q.cast.packet s)).le
  rate s := packet_rate r (q.cast.packet s)
  issue_typed := q.issue_typed
  issue_perm := q.issue_perm
  issue_raw := q.issue_raw
  issue_live := q.issue_live
  issue_price s x d τ :=
    (q.issue_fee s x d 0 τ).mono (by
      rw [sub_zero]
      exact mul_le_mul_of_nonneg_left (t.leak_small.trans
        (show t.s^5 ≤ t.I.dust from by (set_option backward.isDefEq.respectTransparency false in
                                        let qq2 := t.toDial
                                        let qq3 := qq2.s
                                        let qq4 := qq2.I
                                        let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                                        let qq7 := Inv.Scale.H qq4
                                        let qq8 := Cash.Proof.pre qq7 10000 Cash.Proof.eps
                                        let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq8
                                        let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
                                        let qq11 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq10
                                        let qq12 := qq3⁻¹
                                        let qq13 := Cash.Proof.pre (Real.log qq12) 1 Cash.Proof.eps
                                        let qq14 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq13
                                        let qq17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 5000 Cash.Proof.eps)
                                        let qq19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2500 Cash.Proof.eps)
                                        let qq21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 1250 Cash.Proof.eps)
                                        let qq23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 625 Cash.Proof.eps)
                                        let qq25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 624 Cash.Proof.eps)
                                        let qq27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 312 Cash.Proof.eps)
                                        let qq29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 156 Cash.Proof.eps)
                                        let qq31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 78 Cash.Proof.eps)
                                        let qq33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 39 Cash.Proof.eps)
                                        let qq35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 38 Cash.Proof.eps)
                                        let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 19 Cash.Proof.eps)
                                        let qq39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 18 Cash.Proof.eps)
                                        let qq41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 9 Cash.Proof.eps)
                                        let qq43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 8 Cash.Proof.eps)
                                        let qq45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 4 Cash.Proof.eps)
                                        let qq47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq7 2 Cash.Proof.eps)
                                        let qq49 := Cash.Proof.pre qq7 1 Cash.Proof.eps
                                        let qq51 : ℝ := Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps
                                        let qq52 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq51
                                        let qq54 : ℝ := Nat.cast qq2.N
                                        let qq55 := Cash.Proof.pre qq54 10000 Cash.Proof.eps
                                        let qq56 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq55
                                        let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 5000 Cash.Proof.eps)
                                        let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 2500 Cash.Proof.eps)
                                        let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 1250 Cash.Proof.eps)
                                        let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 625 Cash.Proof.eps)
                                        let qq66 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 624 Cash.Proof.eps)
                                        let qq68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 312 Cash.Proof.eps)
                                        let qq70 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 156 Cash.Proof.eps)
                                        let qq72 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 78 Cash.Proof.eps)
                                        let qq74 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 39 Cash.Proof.eps)
                                        let qq76 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 38 Cash.Proof.eps)
                                        let qq78 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 19 Cash.Proof.eps)
                                        let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 18 Cash.Proof.eps)
                                        let qq82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 9 Cash.Proof.eps)
                                        let qq84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 8 Cash.Proof.eps)
                                        let qq86 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 4 Cash.Proof.eps)
                                        let qq88 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq54 2 Cash.Proof.eps)
                                        let qq90 := Cash.Proof.pre qq54 1 Cash.Proof.eps
                                        let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq90
                                        let qq93 : ℝ := Nat.cast qq4.G
                                        let qq94 := Cash.Proof.pre qq93 10000 Cash.Proof.eps
                                        let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq94
                                        let qq97 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 5000 Cash.Proof.eps)
                                        let qq99 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 2500 Cash.Proof.eps)
                                        let qq101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 1250 Cash.Proof.eps)
                                        let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 625 Cash.Proof.eps)
                                        let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 624 Cash.Proof.eps)
                                        let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 312 Cash.Proof.eps)
                                        let qq109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 156 Cash.Proof.eps)
                                        let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 78 Cash.Proof.eps)
                                        let qq113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 39 Cash.Proof.eps)
                                        let qq115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 38 Cash.Proof.eps)
                                        let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 19 Cash.Proof.eps)
                                        let qq119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 18 Cash.Proof.eps)
                                        let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 9 Cash.Proof.eps)
                                        let qq123 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 8 Cash.Proof.eps)
                                        let qq125 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 4 Cash.Proof.eps)
                                        let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq93 2 Cash.Proof.eps)
                                        let qq129 := Cash.Proof.pre qq93 1 Cash.Proof.eps
                                        let qq130 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq129
                                        have qq131 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq130
                                        let qq133 := qq4.L
                                        let qq134 := Cash.Proof.pre qq133 32 Cash.Proof.eps
                                        let qq135 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq134
                                        let qq137 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq133 16 Cash.Proof.eps)
                                        let qq139 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq133 8 Cash.Proof.eps)
                                        let qq141 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq133 4 Cash.Proof.eps)
                                        let qq143 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq133 2 Cash.Proof.eps)
                                        let qq145 := Cash.Proof.pre qq133 1 Cash.Proof.eps
                                        let qq146 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq145
                                        have qq147 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq146
                                        have qq148 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
                                        have qq149 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq150 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
                                        have qq151 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl)
                                          (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq148 (@Cash.Proof.hpos ℝ qq6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6
                                          (⟨2, 0, 0⟩) rfl) qq149 qq150
                                        have qq152 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq153 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
                                        have qq154 := Cash.L.assemble _ _ _ _ _ _ qq151 qq151 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq152 qq153
                                        have qq155 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
                                        have qq156 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq157 := Cash.L.assemble _ _ _ _ _ _ qq154 qq155 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq156 (@Cash.Proof.ajs ℝ _ _ _)
                                        have qq158 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
                                        have qq159 := Cash.Proof.left0 _ _ _ _ _ qq158 (@Cash.Proof.azl ℝ qq6 qq146)
                                        have qq160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq161 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
                                        have qq162 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq160 qq161
                                        have qq163 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
                                        have qq164 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq163
                                        have qq165 := @Cash.Proof.ajs ℝ qq6 qq146 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
                                        have qq166 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq133) qq164 qq165
                                        have qq167 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq166 (And.left (Dial.pay qq2))
                                        have qq168 := @Cash.Proof.cLeaf ℝ qq6 qq145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq169 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq146 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq145) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq158 qq168 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq171 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ qq6 qq145) (@Eq.refl Bool true)
                                        have qq172 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq145)
                                        have qq173 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq170 qq171 qq172) (Cash.L.negD _ _ 5 qq169 (Cash.L.packD _ _ qq167))
                                        have qq174 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq175 := @Cash.Proof.cLeaf ℝ qq6 qq145 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
                                        have qq176 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ qq145) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨1, 0, 999999⟩ qq145) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq174 qq175 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq145) rfl
                                        have qq179 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq146
                                        have qq180 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ qq145) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
                                          ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq146 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq146) qq177 qq178 qq179
                                        have qq181 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq180 (Cash.L.negD _ _ _ qq176 qq173)
                                        have qq182 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq183 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
                                        let qq184 := Cash.Proof.pre (Cash.L.Lg qq146) 1 Cash.Proof.eps
                                        have qq185 := @Cash.Proof.cLeaf ℝ qq6 qq184 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq186 := Cash.Proof.both _ _ _ _ _ _ _ qq185 qq183 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq187 := Cash.Proof.both _ _ _ _ _ _ _ qq182 qq186 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        let qq188 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq184)
                                          (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have qq189 := Cash.L.negD _ _ _ qq187 (@Cash.L.topD ℝ qq6 qq188)
                                        have qq191 := fun (qq144 : Cash.L.D qq146 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq147 qq157 qq159 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl)
                                          (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq144 qq162 qq181 qq189 rfl
                                        have qq193 := fun (qq142 : Cash.L.D qq143 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq133 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq191) (Cash.L.refute _ _ qq191) qq142 rfl
                                        have qq195 := fun (qq140 : Cash.L.D qq141 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq133 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq193) (Cash.L.refute _ _ qq193) qq140 rfl
                                        have qq197 := fun (qq138 : Cash.L.D qq139 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq133 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq195) (Cash.L.refute _ _ qq195) qq138 rfl
                                        have qq199 := fun (qq136 : Cash.L.D qq137 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq133 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq197) (Cash.L.refute _ _ qq197) qq136 rfl
                                        have qq201 := fun (qq132 : Cash.L.D qq135 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq134 _ _ _ (@Cash.Proof.preB ℝ _ qq133 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq199) (Cash.L.refute _ _ qq199) qq132 rfl
                                        have qq202 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq133)
                                        have qq203 := Cash.Proof.preB qq133 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq204 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq203 rfl
                                        have qq205 := Cash.Proof.preB qq133 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq206 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq205 rfl
                                        have qq207 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq202 qq204) qq206
                                        have qq208 := Cash.Proof.preB qq133 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq209 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq208 rfl
                                        have qq210 := Cash.Proof.preB qq133 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq211 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq210 rfl
                                        have qq212 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq207 qq209) qq211
                                        have qq213 := Cash.Proof.preB qq133 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq213 rfl
                                        have qq215 := @Cash.Proof.cLeaf ℝ qq6 qq134 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq216 := @Cash.Proof.normNeg ℝ _ (qq133 ^ 32 :) qq135 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq134) (Cash.Proof.powDouble _ _ _ _ qq212 qq214) qq215
                                        have qq217 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq93) qq216 (@Cash.Proof.ajs ℝ _ qq130 _)
                                        have qq218 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq217 (And.left (And.right (Dial.pay qq2)))
                                        have qq219 := @Cash.Proof.cLeaf ℝ qq6 qq134 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq220 := @Cash.Proof.cLeaf ℝ qq6 qq129 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq221 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq134) qq130 qq135 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq129) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq219 qq220
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq222 := @Cash.Proof.cLeaf ℝ qq6 qq129 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq223 := @Cash.Proof.both ℝ _ qq135 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq129) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq134) qq130 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq215 qq222
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq224 := Cash.L.negD _ _ 6 qq223 (Cash.L.negD _ _ 5 qq221 (Cash.L.packD _ _ qq218))
                                        have qq225 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq135
                                        have qq226 := Cash.Proof.left0 _ _ _ _ _ qq219 (@Cash.Proof.azl ℝ qq6 qq130)
                                        let qq227 := Cash.Proof.pre (Cash.L.Lg qq135) 1 Cash.Proof.eps
                                        have qq228 := @Cash.Proof.cLeaf ℝ qq6 qq227 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq229 := Cash.Proof.pre (Cash.L.Lg qq130) 1 Cash.Proof.eps
                                        let qq230 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq229
                                        have qq231 := Cash.Proof.left1 _ _ _ _ _ qq228 (@Cash.Proof.azr ℝ qq6 qq230)
                                        let qq232 := Cash.Proof.node qq230 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq227)
                                        have qq234 := fun (qq128 : Cash.L.D qq130 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq131 qq225 qq226 qq231 _ _ 5 _ qq128 (Cash.L.refute _ _ qq201) qq224 (@Cash.L.topD ℝ qq6 qq232)
                                          (@Eq.refl Bool true)
                                        have qq236 := fun (qq126 : Cash.L.D qq127 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq234) (Cash.L.refute _ _ qq234) qq126 rfl
                                        have qq238 := fun (qq124 : Cash.L.D qq125 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq236) (Cash.L.refute _ _ qq236) qq124 rfl
                                        have qq240 := fun (qq122 : Cash.L.D qq123 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq238) (Cash.L.refute _ _ qq238) qq122 rfl
                                        have qq242 := fun (qq120 : Cash.L.D qq121 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq240) (Cash.L.refute _ _ qq234) qq120 rfl
                                        have qq244 := fun (qq118 : Cash.L.D qq119 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq242) (Cash.L.refute _ _ qq242) qq118 rfl
                                        have qq246 := fun (qq116 : Cash.L.D qq117 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq244) (Cash.L.refute _ _ qq234) qq116 rfl
                                        have qq248 := fun (qq114 : Cash.L.D qq115 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq246) (Cash.L.refute _ _ qq246) qq114 rfl
                                        have qq250 := fun (qq112 : Cash.L.D qq113 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq248) (Cash.L.refute _ _ qq234) qq112 rfl
                                        have qq252 := fun (qq110 : Cash.L.D qq111 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq250) (Cash.L.refute _ _ qq250) qq110 rfl
                                        have qq254 := fun (qq108 : Cash.L.D qq109 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq252) (Cash.L.refute _ _ qq252) qq108 rfl
                                        have qq256 := fun (qq106 : Cash.L.D qq107 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq254) (Cash.L.refute _ _ qq254) qq106 rfl
                                        have qq258 := fun (qq104 : Cash.L.D qq105 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq256) (Cash.L.refute _ _ qq256) qq104 rfl
                                        have qq260 := fun (qq102 : Cash.L.D qq103 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq258) (Cash.L.refute _ _ qq234) qq102 rfl
                                        have qq262 := fun (qq100 : Cash.L.D qq101 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq260) (Cash.L.refute _ _ qq260) qq100 rfl
                                        have qq264 := fun (qq98 : Cash.L.D qq99 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq262) (Cash.L.refute _ _ qq262) qq98 rfl
                                        have qq266 := fun (qq96 : Cash.L.D qq97 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq264) (Cash.L.refute _ _ qq264) qq96 rfl
                                        have qq268 := fun (qq92 : Cash.L.D qq95 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq94 _ _ _ (@Cash.Proof.preB ℝ _ qq93 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq266) (Cash.L.refute _ _ qq266) qq92 rfl
                                        have qq269 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq93)
                                        have qq270 := Cash.Proof.preB qq93 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq270 rfl
                                        have qq272 := Cash.Proof.preB qq93 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
                                        have qq274 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq269 qq271) qq273
                                        have qq275 := Cash.Proof.preB qq93 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq275 rfl
                                        have qq277 := Cash.Proof.preB qq93 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq277 rfl
                                        have qq279 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq274 qq276) (@Cash.Proof.normAtom ℝ qq6 qq93) qq278
                                        have qq280 := Cash.Proof.preB qq93 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq280 rfl
                                        have qq282 := Cash.Proof.preB qq93 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq282 rfl
                                        have qq284 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq279 qq281) (@Cash.Proof.normAtom ℝ qq6 qq93) qq283
                                        have qq285 := Cash.Proof.preB qq93 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq285 rfl
                                        have qq287 := Cash.Proof.preB qq93 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq287 rfl
                                        have qq289 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq284 qq286) (@Cash.Proof.normAtom ℝ qq6 qq93) qq288
                                        have qq290 := Cash.Proof.preB qq93 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq290 rfl
                                        have qq292 := Cash.Proof.preB qq93 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq293 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq292 rfl
                                        have qq294 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq289 qq291) qq293
                                        have qq295 := Cash.Proof.preB qq93 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq295 rfl
                                        have qq297 := Cash.Proof.preB qq93 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq298 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq297 rfl
                                        have qq299 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq294 qq296) qq298
                                        have qq300 := Cash.Proof.preB qq93 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq300 rfl
                                        have qq302 := Cash.Proof.powSucc _ _ _ _ _ qq299 (@Cash.Proof.normAtom ℝ qq6 qq93) qq301
                                        have qq303 := Cash.Proof.preB qq93 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq304 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq303 rfl
                                        have qq305 := Cash.Proof.preB qq93 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq306 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq305 rfl
                                        have qq307 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq302 qq304) qq306
                                        have qq308 := Cash.Proof.preB qq93 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq309 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq308 rfl
                                        have qq310 := Cash.Proof.preB qq93 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq311 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq310 rfl
                                        have qq312 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq307 qq309) qq311
                                        have qq313 := @Cash.Proof.cLeaf ℝ qq6 qq94 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq314 := @Cash.Proof.normNeg ℝ _ (qq93 ^ 10000 :) qq95 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq94) qq312 qq313
                                        have qq315 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq54) qq314 (@Cash.Proof.ajs ℝ _ qq91 _)
                                        have qq316 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
                                        have qq317 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq315 qq316
                                        have qq318 := @Cash.Proof.cLeaf ℝ qq6 qq94 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq319 := @Cash.Proof.cLeaf ℝ qq6 qq90 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq320 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq94) qq91 qq95 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq90) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq318 qq319 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq321 := @Cash.Proof.cLeaf ℝ qq6 qq90 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq322 := @Cash.Proof.both ℝ _ qq95 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq90) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq94) qq91 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq313 qq321 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq323 := Cash.L.negD _ _ 6 qq322 (Cash.L.negD _ _ 5 qq320 (Cash.L.packD _ _ qq317))
                                        have qq324 := Cash.Proof.left0 _ _ _ _ _ qq318 (@Cash.Proof.azl ℝ qq6 qq91)
                                        let qq325 := Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps
                                        have qq326 := @Cash.Proof.cLeaf ℝ qq6 qq325 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq327 := Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps
                                        let qq328 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq327
                                        have qq329 := Cash.Proof.left0 _ _ _ _ _ qq326 (@Cash.Proof.azl ℝ qq6 qq328)
                                        have qq330 := @Cash.Proof.cLeaf ℝ qq6 qq325 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq331 := @Cash.Proof.cLeaf ℝ qq6 qq327 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq332 := Cash.Proof.both _ _ _ _ _ _ _ qq330 qq331 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        let qq333 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq325
                                        let qq334 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq327
                                        let qq335 := Cash.Proof.node qq333 qq334
                                        have qq336 := Cash.L.negD _ _ _ qq332 (@Cash.L.topD ℝ qq6 qq335)
                                        have qq338 := fun (qq89 : Cash.L.D qq91 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq95) qq324 qq329 _ _ 5 7 qq89 (Cash.L.refute _ _ qq268) qq323 qq336 (@Eq.refl Bool true)
                                        have qq340 := fun (qq87 : Cash.L.D qq88 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq338) (Cash.L.refute _ _ qq338) qq87 rfl
                                        have qq342 := fun (qq85 : Cash.L.D qq86 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq340) (Cash.L.refute _ _ qq340) qq85 rfl
                                        have qq344 := fun (qq83 : Cash.L.D qq84 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq342) (Cash.L.refute _ _ qq342) qq83 rfl
                                        have qq346 := fun (qq81 : Cash.L.D qq82 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq344) (Cash.L.refute _ _ qq338) qq81 rfl
                                        have qq348 := fun (qq79 : Cash.L.D qq80 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq346) (Cash.L.refute _ _ qq346) qq79 rfl
                                        have qq350 := fun (qq77 : Cash.L.D qq78 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq348) (Cash.L.refute _ _ qq338) qq77 rfl
                                        have qq352 := fun (qq75 : Cash.L.D qq76 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq350) (Cash.L.refute _ _ qq350) qq75 rfl
                                        have qq354 := fun (qq73 : Cash.L.D qq74 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq352) (Cash.L.refute _ _ qq338) qq73 rfl
                                        have qq356 := fun (qq71 : Cash.L.D qq72 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq354) (Cash.L.refute _ _ qq354) qq71 rfl
                                        have qq358 := fun (qq69 : Cash.L.D qq70 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq356) (Cash.L.refute _ _ qq356) qq69 rfl
                                        have qq360 := fun (qq67 : Cash.L.D qq68 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq358) (Cash.L.refute _ _ qq358) qq67 rfl
                                        have qq362 := fun (qq65 : Cash.L.D qq66 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq360) (Cash.L.refute _ _ qq360) qq65 rfl
                                        have qq364 := fun (qq63 : Cash.L.D qq64 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq362) (Cash.L.refute _ _ qq338) qq63 rfl
                                        have qq366 := fun (qq61 : Cash.L.D qq62 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq364) (Cash.L.refute _ _ qq364) qq61 rfl
                                        have qq368 := fun (qq59 : Cash.L.D qq60 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq366) (Cash.L.refute _ _ qq366) qq59 rfl
                                        have qq370 := fun (qq57 : Cash.L.D qq58 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq368) (Cash.L.refute _ _ qq368) qq57 rfl
                                        have qq372 := fun (qq53 : Cash.L.D qq56 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq55 _ _ _ (@Cash.Proof.preB ℝ _ qq54 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq370) (Cash.L.refute _ _ qq370) qq53 rfl
                                        have qq373 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq54)
                                        have qq374 := Cash.Proof.preB qq54 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq375 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq374 rfl
                                        have qq376 := Cash.Proof.preB qq54 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq376 rfl
                                        have qq378 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq373 qq375) qq377
                                        have qq379 := Cash.Proof.preB qq54 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq380 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq379 rfl
                                        have qq381 := Cash.Proof.preB qq54 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq381 rfl
                                        have qq383 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq378 qq380) (@Cash.Proof.normAtom ℝ qq6 qq54) qq382
                                        have qq384 := Cash.Proof.preB qq54 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq385 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq384 rfl
                                        have qq386 := Cash.Proof.preB qq54 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq386 rfl
                                        have qq388 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq383 qq385) (@Cash.Proof.normAtom ℝ qq6 qq54) qq387
                                        have qq389 := Cash.Proof.preB qq54 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq390 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq389 rfl
                                        have qq391 := Cash.Proof.preB qq54 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq391 rfl
                                        have qq393 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq388 qq390) (@Cash.Proof.normAtom ℝ qq6 qq54) qq392
                                        have qq394 := Cash.Proof.preB qq54 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq394 rfl
                                        have qq396 := Cash.Proof.preB qq54 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq396 rfl
                                        have qq398 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq393 qq395) qq397
                                        have qq399 := Cash.Proof.preB qq54 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq399 rfl
                                        have qq401 := Cash.Proof.preB qq54 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq401 rfl
                                        have qq403 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq398 qq400) qq402
                                        have qq404 := Cash.Proof.preB qq54 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq405 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq404 rfl
                                        have qq406 := Cash.Proof.powSucc _ _ _ _ _ qq403 (@Cash.Proof.normAtom ℝ qq6 qq54) qq405
                                        have qq407 := Cash.Proof.preB qq54 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq408 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq407 rfl
                                        have qq409 := Cash.Proof.preB qq54 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq409 rfl
                                        have qq411 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq406 qq408) qq410
                                        have qq412 := Cash.Proof.preB qq54 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq413 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq412 rfl
                                        have qq414 := Cash.Proof.preB qq54 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq415 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq414 rfl
                                        have qq416 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq411 qq413) qq415
                                        have qq417 := @Cash.Proof.cLeaf ℝ qq6 qq55 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq418 := @Cash.Proof.normNeg ℝ _ (qq54 ^ 10000 :) qq56 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq55) qq416 qq417
                                        have qq419 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq418 (@Cash.Proof.ajs ℝ _ qq52 _)
                                        have qq420 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
                                        have qq421 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq419 (And.left qq420)
                                        have qq422 := @Cash.Proof.cLeaf ℝ qq6 qq55 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq423 := @Cash.Proof.cLeaf ℝ qq6 qq51 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq424 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq55) qq52 qq56 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq51) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq422 qq423 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq425 := @Cash.Proof.cLeaf ℝ qq6 qq51 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq426 := @Cash.Proof.both ℝ _ qq56 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq51) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq55) qq52 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq417 qq425 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq427 := Cash.L.negD _ _ 6 qq426 (Cash.L.negD _ _ 5 qq424 (Cash.L.packD _ _ qq421))
                                        have qq428 := Cash.Proof.left0 _ _ _ _ _ qq422 (@Cash.Proof.azl ℝ qq6 qq52)
                                        let qq429 := Cash.Proof.pre (Cash.L.Lg qq56) 1 Cash.Proof.eps
                                        have qq430 := @Cash.Proof.cLeaf ℝ qq6 qq429 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq431 := Cash.Proof.pre (Cash.L.Lg qq52) 1 Cash.Proof.eps
                                        let qq432 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq431
                                        have qq433 := Cash.Proof.left1 _ _ _ _ _ qq430 (@Cash.Proof.azr ℝ qq6 qq432)
                                        let qq434 := Cash.Proof.node qq432 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq429)
                                        have qq436 := fun (qq50 : Cash.L.D qq52 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq52)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq56) qq428 qq433 _ _ 5 _ qq50 (Cash.L.refute _ _ qq372) qq427 (@Cash.L.topD ℝ qq6 qq434) (@Eq.refl Bool true)
                                        have qq437 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq7 _ _ _ _ (@Cash.Proof.normAtom ℝ _ qq7) (@Cash.Proof.normNeg ℝ _ _ qq52 _ (@Cash.Proof.normAtom ℝ _ _) qq423)
                                          (@Cash.Proof.ajs ℝ _ _ _)) (And.left (And.right qq420))
                                        have qq438 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq439 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq51) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) qq52 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq425 qq438
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq440 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq7) (@Cash.Proof.normAtom ℝ _ _)
                                        have qq441 := @Cash.Proof.cLeaf ℝ qq6 qq49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq442 := @Cash.Proof.left1 ℝ _ qq52 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq49) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) Cash.Proof.z qq52 qq441 (@Cash.Proof.azr ℝ qq6 qq52)
                                        let qq443 := Cash.Proof.pre (Real.log qq7) 1 Cash.Proof.eps
                                        have qq444 := @Cash.Proof.cLeaf ℝ qq6 qq443 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq445 := Cash.Proof.left1 _ _ _ _ _ qq444 (@Cash.Proof.azr ℝ qq6 qq432)
                                        let qq446 := Cash.Proof.node qq432 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq443)
                                        have qq448 := fun (qq48 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq49) 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq52) qq440 qq442 qq445 _ _ 6 _
                                          (Cash.L.refute _ _ qq436) qq48 (Cash.L.negD _ _ 5 qq439 (Cash.L.packD _ _ qq437)) (@Cash.L.topD ℝ qq6 qq446) (@Eq.refl Bool true)
                                        have qq450 := fun (qq46 : Cash.L.D qq47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq448) (Cash.L.refute _ _ qq448) qq46 rfl
                                        have qq452 := fun (qq44 : Cash.L.D qq45 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq450) (Cash.L.refute _ _ qq450) qq44 rfl
                                        have qq454 := fun (qq42 : Cash.L.D qq43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq452) (Cash.L.refute _ _ qq452) qq42 rfl
                                        have qq456 := fun (qq40 : Cash.L.D qq41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq454) (Cash.L.refute _ _ qq448) qq40 rfl
                                        have qq458 := fun (qq38 : Cash.L.D qq39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq456) (Cash.L.refute _ _ qq456) qq38 rfl
                                        have qq460 := fun (qq36 : Cash.L.D qq37 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq458) (Cash.L.refute _ _ qq448) qq36 rfl
                                        have qq462 := fun (qq34 : Cash.L.D qq35 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq460) (Cash.L.refute _ _ qq460) qq34 rfl
                                        have qq464 := fun (qq32 : Cash.L.D qq33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq462) (Cash.L.refute _ _ qq448) qq32 rfl
                                        have qq466 := fun (qq30 : Cash.L.D qq31 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq464) (Cash.L.refute _ _ qq464) qq30 rfl
                                        have qq468 := fun (qq28 : Cash.L.D qq29 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq466) (Cash.L.refute _ _ qq466) qq28 rfl
                                        have qq470 := fun (qq26 : Cash.L.D qq27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq468) (Cash.L.refute _ _ qq468) qq26 rfl
                                        have qq472 := fun (qq24 : Cash.L.D qq25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq470) (Cash.L.refute _ _ qq470) qq24 rfl
                                        have qq474 := fun (qq22 : Cash.L.D qq23 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq472) (Cash.L.refute _ _ qq448) qq22 rfl
                                        have qq476 := fun (qq20 : Cash.L.D qq21 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq474) (Cash.L.refute _ _ qq474) qq20 rfl
                                        have qq478 := fun (qq18 : Cash.L.D qq19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq476) (Cash.L.refute _ _ qq476) qq18 rfl
                                        have qq480 := fun (qq16 : Cash.L.D qq17 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq478) (Cash.L.refute _ _ qq478) qq16 rfl
                                        have qq482 := fun (qq15 : Cash.L.D qq9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ qq8 _ _ _ (@Cash.Proof.preB ℝ _ qq7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                                          (Cash.L.refute _ _ qq480) (Cash.L.refute _ _ qq480) qq15 rfl
                                        have qq483 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq7)
                                        have qq484 := Cash.Proof.preB qq7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq485 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq484 rfl
                                        have qq486 := Cash.Proof.preB qq7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq487 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq486 rfl
                                        have qq488 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq483 qq485) qq487
                                        have qq489 := Cash.Proof.preB qq7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq490 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq489 rfl
                                        have qq491 := Cash.Proof.preB qq7 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq491 rfl
                                        have qq493 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq488 qq490) (@Cash.Proof.normAtom ℝ qq6 qq7) qq492
                                        have qq494 := Cash.Proof.preB qq7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq495 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq494 rfl
                                        have qq496 := Cash.Proof.preB qq7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq496 rfl
                                        have qq498 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq493 qq495) (@Cash.Proof.normAtom ℝ qq6 qq7) qq497
                                        have qq499 := Cash.Proof.preB qq7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq500 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq499 rfl
                                        have qq501 := Cash.Proof.preB qq7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq502 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq501 rfl
                                        have qq503 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq498 qq500) (@Cash.Proof.normAtom ℝ qq6 qq7) qq502
                                        have qq504 := Cash.Proof.preB qq7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq505 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq504 rfl
                                        have qq506 := Cash.Proof.preB qq7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq507 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq506 rfl
                                        have qq508 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq503 qq505) qq507
                                        have qq509 := Cash.Proof.preB qq7 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq510 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq509 rfl
                                        have qq511 := Cash.Proof.preB qq7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq511 rfl
                                        have qq513 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq508 qq510) qq512
                                        have qq514 := Cash.Proof.preB qq7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq515 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq514 rfl
                                        have qq516 := Cash.Proof.powSucc _ _ _ _ _ qq513 (@Cash.Proof.normAtom ℝ qq6 qq7) qq515
                                        have qq517 := Cash.Proof.preB qq7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq518 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq517 rfl
                                        have qq519 := Cash.Proof.preB qq7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq519 rfl
                                        have qq521 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq516 qq518) qq520
                                        have qq522 := Cash.Proof.preB qq7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq523 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq522 rfl
                                        have qq524 := Cash.Proof.preB qq7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq524 rfl
                                        have qq526 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq521 qq523) qq525
                                        have qq527 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq528 := @Cash.Proof.normNeg ℝ _ (qq7 ^ 10000 :) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) qq526 qq527
                                        let qq529 := Cash.Proof.pre qq12 1 Cash.Proof.eps
                                        have qq530 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq529) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8)
                                        have qq531 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq12) qq528 qq530
                                        have qq532 := And.left (And.right (And.right (And.right qq420)))
                                        have qq533 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq531 qq532
                                        have qq534 := @Cash.Proof.cLeaf ℝ qq6 qq8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq535 := @Cash.Proof.cLeaf ℝ qq6 qq529 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq536 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq8) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq529) qq9 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq529) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq534 qq535
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq538 := fun (qq5 : Cash.L.D (Cash.Proof.node qq11 qq14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq9) (@Cash.L.linkGiven ℝ _ _ qq12 _ _
                                          (@Cash.Proof.normAtom ℝ _ qq12) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ qq9 _ _ _ qq9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ qq9))
                                          (@Cash.Proof.left1 ℝ _ qq11 qq14 _ _ qq11 (@Cash.Proof.cLeaf ℝ _ qq13 _ _ rfl) (@Cash.Proof.azr ℝ _ qq11)) _ _ 6 _ (Cash.L.refute _ _ qq482) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq536
                                          (Cash.L.packD _ _ qq533)) qq5 rfl
                                        have qq539 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq540 := @Cash.Proof.cLeaf ℝ qq6 qq13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq541 := Cash.Proof.both _ _ _ _ _ _ _ qq539 qq540 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq542 := Cash.L.negD _ _ _ qq541 (Cash.L.refute _ _ qq538)
                                        let qq543 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq13
                                        have qq544 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq543) Cash.Proof.Kind.ge qq542
                                        have qq545 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
                                        have qq546 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq547 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
                                        have qq548 := Cash.L.log2Upper _ _ qq148 (Cash.Proof.left1 _ _ _ _ _ qq546 qq547)
                                        have qq549 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq550 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have qq551 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq550 rfl
                                        have qq552 := Cash.Proof.mulL _ _ _ _ _ _ qq549 qq551 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq553 := Cash.L.posScaleD _ _ _ 1 qq545 qq552 (Cash.L.packD _ _ qq548)
                                        have qq554 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq553
                                        have qq555 := @Cash.Proof.hpos ℝ qq6 (⟨2735975327374928392891387008, 0, 89284⟩) rfl
                                        have qq556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2735975327374928392891387008, 0, 89284⟩) (⟨2735975327374928392891387008, 0, 89284⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq557 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨2735975327374928392891387008, 0, 89284⟩) (⟨0, 789435596608255280640000000, 17856⟩) qq550 rfl
                                        have qq558 := Cash.Proof.mulL _ _ _ _ _ _ qq556 qq557 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq559 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq107
                                        have qq560 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq105
                                        let qq561 := Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps
                                        have qq562 := @Cash.Proof.aLeaf ℝ qq6 qq561 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq563 := @Cash.Proof.cLeaf ℝ qq6 qq561 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq564 := Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps
                                        let qq565 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq564
                                        have qq566 := Cash.Proof.left1 _ _ _ _ _ qq563 (@Cash.Proof.azr ℝ qq6 qq565)
                                        have qq567 := Cash.L.sqLinked _ _ _ _ _ _ qq559 qq560 qq298 qq562 qq566
                                        have qq568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1599968000, 0, 0⟩) (⟨1599968000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq564) (@Eq.refl Bool true)
                                        have qq569 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1599968000, 0, 0⟩) (⟨0, 3199936000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq561) (@Eq.refl Bool true)
                                        let qq570 := Cash.Proof.leaf ⟨1599968000, 0, 0⟩ qq564
                                        let qq571 := Cash.Proof.leaf ⟨0, 3199936000, 0⟩ qq561
                                        have qq572 := Cash.Proof.mulL _ _ _ _ _ _ qq568 qq569 (@Cash.Proof.aj ℝ qq6 qq570 qq571)
                                        have qq573 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq567)) qq572
                                        have qq574 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq554 qq555 qq558) qq573 (@Cash.Proof.both ℝ _ _ _ qq570 qq571 _ _ _ (@Cash.Proof.aj ℝ _ _ qq570)
                                          (@Cash.Proof.ajs ℝ _ _ qq571) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq575 := Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps
                                        have qq576 := @Cash.Proof.aLeaf ℝ qq6 qq575 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq577 := @Cash.Proof.cLeaf ℝ qq6 qq575 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq578 := Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps
                                        let qq579 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq578
                                        have qq580 := Cash.Proof.left1 _ _ _ _ _ qq577 (@Cash.Proof.azr ℝ qq6 qq579)
                                        have qq581 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq60) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq58) qq413 qq576 qq580
                                        have qq582 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99998, 0, 4⟩) (⟨99998, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq578) (@Eq.refl Bool true)
                                        have qq583 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨99998, 0, 4⟩) (⟨0, 199996, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq575) (@Eq.refl Bool true)
                                        let qq584 := Cash.Proof.leaf ⟨99998, 0, 4⟩ qq578
                                        let qq585 := Cash.Proof.leaf ⟨0, 199996, 4⟩ qq575
                                        have qq586 := Cash.Proof.mulL _ _ _ _ _ _ qq582 qq583 (@Cash.Proof.aj ℝ qq6 qq584 qq585)
                                        have qq587 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq581)) qq586
                                        have qq588 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq574 qq587 (@Cash.Proof.right0 ℝ _ qq584 qq585 _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq584 _ _ (@Cash.Proof.aj ℝ _ _ qq584)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq585))
                                        let qq589 := Cash.Proof.pre (Cash.L.Lg qq86) 1 Cash.Proof.eps
                                        have qq590 := @Cash.Proof.aLeaf ℝ qq6 qq589 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq591 := @Cash.Proof.cLeaf ℝ qq6 qq589 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq592 := Cash.Proof.pre (Cash.L.Lg qq84) 1 Cash.Proof.eps
                                        let qq593 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq592
                                        have qq594 := Cash.Proof.left1 _ _ _ _ _ qq591 (@Cash.Proof.azr ℝ qq6 qq593)
                                        have qq595 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq86) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) qq380 qq590 qq594
                                        have qq596 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51198976, 0, 4⟩) (⟨51198976, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq592) (@Eq.refl Bool true)
                                        have qq597 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51198976, 0, 4⟩) (⟨0, 102397952, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq589) (@Eq.refl Bool true)
                                        let qq598 := Cash.Proof.leaf ⟨51198976, 0, 4⟩ qq592
                                        let qq599 := Cash.Proof.leaf ⟨0, 102397952, 4⟩ qq589
                                        have qq600 := Cash.Proof.mulL _ _ _ _ _ _ qq596 qq597 (@Cash.Proof.aj ℝ qq6 qq598 qq599)
                                        have qq601 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq595)) qq600
                                        let qq602 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2735975327374928392891387008, 0, 89284⟩ Cash.Proof.eps) qq570) qq584
                                        let qq603 := Cash.Proof.node qq602 qq598
                                        have qq604 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq602 qq598) (@Cash.Proof.aj ℝ qq6 qq603 qq599)
                                        let qq605 := Cash.Proof.node qq603 qq599
                                        let qq606 := Cash.Proof.node qq571 (Cash.Proof.leaf ⟨0, 789435596608255280640000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq607 := Cash.Proof.left0 _ _ _ _ _ qq604 (@Cash.Proof.aj ℝ qq6 qq605 qq606)
                                        have qq608 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq605 qq606) qq585
                                        have qq609 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq588 qq601 (Cash.Proof.left0 _ _ _ _ _ qq607 qq608)
                                        let qq611 := Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps
                                        let qq612 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq611
                                        let qq613 := Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps
                                        let qq614 := Cash.Proof.node (Cash.Proof.node qq612 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq229)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq613)
                                        have qq615 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq119
                                        have qq616 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq117
                                        let qq617 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq613
                                        have qq618 := @Cash.Proof.cLeaf ℝ qq6 qq613 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq619 := @Cash.Proof.cLeaf ℝ qq6 qq229 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq620 := Cash.Proof.left1 _ _ _ _ _ qq619 (@Cash.Proof.azr ℝ qq6 qq612)
                                        have qq621 := Cash.Proof.both _ _ _ _ _ _ _ qq620 qq618 (@Cash.Proof.azr ℝ qq6 qq612)
                                        have qq622 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq615 qq131 qq616 qq283 (@Cash.Proof.ajs ℝ qq6 qq617 qq230) qq621
                                        have qq623 := @Cash.L.weaken ℝ _ qq117 1 3 rfl (Cash.L.refute _ _ qq246)
                                        have qq624 := fun (qq610 : Cash.L.D qq614 3) => Cash.L.orClash _ _ _ _ qq622 qq623 qq610
                                        have qq625 := @Cash.L.unpackD ℝ qq6 qq614 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq624)
                                        have qq626 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨51198976000, 0, 0⟩) (⟨0, 51198976000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq613) (@Eq.refl Bool true)
                                        have qq627 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51198976000, 0, 0⟩) (⟨51198976000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq611) (@Eq.refl Bool true)
                                        have qq628 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨51198976000, 0, 0⟩) (⟨0, 51198976000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        let qq629 := Cash.Proof.leaf ⟨51198976000, 0, 0⟩ qq611
                                        let qq630 := Cash.Proof.leaf ⟨0, 51198976000, 0⟩ qq229
                                        have qq631 := Cash.Proof.mulL _ _ _ _ _ _ qq627 qq628 (@Cash.Proof.aj ℝ qq6 qq629 qq630)
                                        let qq632 := Cash.Proof.leaf ⟨0, 51198976000, 0⟩ qq613
                                        have qq633 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq629 qq630) qq632
                                        have qq634 := Cash.Proof.heqMul _ _ _ qq625 (Cash.Proof.mulL _ _ _ _ _ _ qq631 qq626 qq633)
                                        have qq635 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have qq636 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq635 rfl
                                        have qq637 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have qq638 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq637 (@Eq.refl Bool true)
                                        have qq639 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
                                        have qq640 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq641 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq148 qq155 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq636 qq638 (Cash.Proof.left1 _ _ _ _ _ qq639 qq640)
                                          (@Eq.refl Bool true)
                                        have qq642 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq550 rfl
                                        have qq643 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
                                        have qq644 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq643 (@Eq.refl Bool true)
                                        have qq645 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩
                                          (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq646 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq644 qq642 qq645) (Cash.L.packD _ _ qq641)
                                        have qq647 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq646
                                        have qq648 := @Cash.Proof.hpos ℝ qq6 (⟨31999360000000, 0, 0⟩) rfl
                                        have qq649 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨31999360000000, 0, 0⟩) (⟨0, 7960672783360000000, 17856⟩) qq550 rfl
                                        have qq650 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999360000000, 0, 0⟩) (⟨31999360000000, 0, 0⟩) qq643 rfl
                                        have qq651 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨31999360000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨0, 7960672783360000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq652 := Cash.Proof.hmul _ _ _ _ _ qq647 qq648 (Cash.Proof.mulL _ _ _ _ _ _ qq650 qq649 qq651)
                                        have qq653 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq634 qq652 (@Cash.Proof.left0 ℝ _ _ qq632 _ _ _ (@Cash.Proof.both ℝ _ qq629 qq630 _ _ _ _ _ (@Cash.Proof.aj ℝ _ qq629 _)
                                          (@Cash.Proof.aj ℝ _ qq630 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq632))
                                        let qq654 := Cash.Proof.pre (Cash.L.Lg qq31) 1 Cash.Proof.eps
                                        have qq655 := @Cash.Proof.aLeaf ℝ qq6 qq654 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq656 := @Cash.Proof.cLeaf ℝ qq6 qq654 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq657 := Cash.Proof.pre (Cash.L.Lg qq29) 1 Cash.Proof.eps
                                        let qq658 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq657
                                        have qq659 := Cash.Proof.left1 _ _ _ _ _ qq656 (@Cash.Proof.azr ℝ qq6 qq658)
                                        have qq660 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq31) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq29) qq507 qq655 qq659
                                        have qq661 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq657) (@Eq.refl Bool true)
                                        have qq662 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq654) (@Eq.refl Bool true)
                                        let qq663 := Cash.Proof.leaf ⟨64, 0, 0⟩ qq657
                                        let qq664 := Cash.Proof.leaf ⟨0, 128, 0⟩ qq654
                                        have qq665 := Cash.Proof.mulL _ _ _ _ _ _ qq661 qq662 (@Cash.Proof.aj ℝ qq6 qq663 qq664)
                                        have qq666 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq660)) qq665
                                        let qq667 := Cash.Proof.pre (Cash.L.Lg qq88) 1 Cash.Proof.eps
                                        have qq668 := @Cash.Proof.aLeaf ℝ qq6 qq667 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq669 := @Cash.Proof.cLeaf ℝ qq6 qq667 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq670 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq589)
                                        have qq671 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq88) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq86) qq377 qq668 (Cash.Proof.left1 _ _ _ _ _ qq669 qq670)
                                        have qq672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102397952, 0, 4⟩) (⟨102397952, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq589) rfl
                                        have qq673 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102397952, 0, 4⟩) (⟨0, 204795904, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq667) (@Eq.refl Bool true)
                                        let qq674 := Cash.Proof.leaf ⟨102397952, 0, 4⟩ qq589
                                        let qq675 := Cash.Proof.leaf ⟨0, 204795904, 4⟩ qq667
                                        have qq676 := Cash.Proof.mulL _ _ _ _ _ _ qq672 qq673 (@Cash.Proof.aj ℝ qq6 qq674 qq675)
                                        have qq677 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq671)) qq676
                                        let qq679 := Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps
                                        let qq680 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq679
                                        let qq681 := Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps
                                        let qq682 := Cash.Proof.node (Cash.Proof.node qq680 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq681)) qq334
                                        let qq683 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq681
                                        have qq684 := @Cash.Proof.cLeaf ℝ qq6 qq681 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq685 := @Cash.Proof.left1 ℝ _ qq680 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq681) qq683 Cash.Proof.z qq680 qq684 (@Cash.Proof.azr ℝ qq6 qq680)
                                        have qq686 := Cash.Proof.both _ _ _ _ _ _ _ qq685 qq331 (@Cash.Proof.azr ℝ qq6 qq680)
                                        have qq687 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq78) qq387 (@Cash.Proof.aj ℝ qq6 qq683 qq328) qq686
                                        have qq688 := @Cash.L.weaken ℝ _ qq78 1 3 rfl (Cash.L.refute _ _ qq350)
                                        have qq689 := fun (qq678 : Cash.L.D qq682 3) => Cash.L.orClash _ _ _ _ qq687 qq688 qq678
                                        have qq690 := @Cash.L.unpackD ℝ qq6 qq682 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq689)
                                        have qq691 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25599488, 0, 4⟩) (⟨0, 25599488, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        have qq692 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25599488, 0, 4⟩) (⟨25599488, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq679) (@Eq.refl Bool true)
                                        have qq693 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25599488, 0, 4⟩) (⟨0, 25599488, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq681) (@Eq.refl Bool true)
                                        let qq694 := Cash.Proof.leaf ⟨25599488, 0, 4⟩ qq679
                                        let qq695 := Cash.Proof.leaf ⟨0, 25599488, 4⟩ qq681
                                        have qq696 := Cash.Proof.mulL _ _ _ _ _ _ qq692 qq693 (@Cash.Proof.aj ℝ qq6 qq694 qq695)
                                        let qq697 := Cash.Proof.leaf ⟨0, 25599488, 4⟩ qq327
                                        have qq698 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq694 qq695) qq697
                                        have qq699 := Cash.Proof.heqMul _ _ _ qq690 (Cash.Proof.mulL _ _ _ _ _ _ qq696 qq691 qq698)
                                        let qq700 := Cash.Proof.node qq674 qq694
                                        have qq701 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq674 qq694) (@Cash.Proof.aj ℝ qq6 qq700 qq675)
                                        let qq702 := Cash.Proof.node qq700 qq675
                                        have qq703 := Cash.Proof.right0 _ _ _ _ _ qq701 (@Cash.Proof.aj ℝ qq6 qq702 qq695)
                                        have qq704 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq702 qq695) qq697
                                        have qq705 := Cash.Proof.hadd _ _ _ _ _ qq677 qq699 (Cash.Proof.right0 _ _ _ _ _ qq703 qq704)
                                        have qq706 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq127
                                        have qq707 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq125
                                        let qq708 := Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps
                                        have qq709 := @Cash.Proof.aLeaf ℝ qq6 qq708 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq710 := @Cash.Proof.cLeaf ℝ qq6 qq708 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq711 := Cash.Proof.pre (Cash.L.Lg qq125) 1 Cash.Proof.eps
                                        let qq712 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq711
                                        have qq713 := Cash.Proof.left1 _ _ _ _ _ qq710 (@Cash.Proof.azr ℝ qq6 qq712)
                                        have qq714 := Cash.L.sqLinked _ _ _ _ _ _ qq706 qq707 qq273 qq709 qq713
                                        have qq715 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204795904000, 0, 0⟩) (⟨204795904000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq711) (@Eq.refl Bool true)
                                        have qq716 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204795904000, 0, 0⟩) (⟨0, 409591808000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq708) (@Eq.refl Bool true)
                                        let qq717 := Cash.Proof.leaf ⟨204795904000, 0, 0⟩ qq711
                                        let qq718 := Cash.Proof.leaf ⟨0, 409591808000, 0⟩ qq708
                                        have qq719 := Cash.Proof.mulL _ _ _ _ _ _ qq715 qq716 (@Cash.Proof.aj ℝ qq6 qq717 qq718)
                                        have qq720 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq714)) qq719
                                        let qq721 := Cash.Proof.node qq700 qq717
                                        have qq722 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq700 qq717) (@Cash.Proof.aj ℝ qq6 qq721 qq675)
                                        let qq723 := Cash.Proof.node qq721 qq675
                                        have qq724 := Cash.Proof.left0 _ _ _ _ _ qq722 (@Cash.Proof.aj ℝ qq6 qq723 qq695)
                                        let qq725 := Cash.Proof.node qq718 qq697
                                        have qq726 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq723 qq695) qq725
                                        have qq727 := Cash.Proof.both _ _ _ _ _ _ _ qq724 (@Cash.Proof.ajs ℝ qq6 qq697 qq718) qq726
                                        have qq728 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq705 qq720 qq727
                                        let qq729 := Cash.Proof.node qq663 qq721
                                        have qq730 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq663 qq721) (@Cash.Proof.aj ℝ qq6 qq729 qq675)
                                        let qq731 := Cash.Proof.node qq729 qq675
                                        have qq732 := Cash.Proof.right0 _ _ _ _ _ qq730 (@Cash.Proof.aj ℝ qq6 qq731 qq695)
                                        let qq733 := Cash.Proof.node qq731 qq695
                                        have qq734 := Cash.Proof.right0 _ _ _ _ _ qq732 (@Cash.Proof.aj ℝ qq6 qq733 qq725)
                                        have qq735 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq733 qq725) qq664
                                        have qq736 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq666 qq728 (Cash.Proof.left0 _ _ _ _ _ qq734 qq735)
                                        have qq737 := @Cash.Proof.aLeaf ℝ qq6 qq327 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq738 := @Cash.Proof.cLeaf ℝ qq6 qq327 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq739 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq667)
                                        have qq740 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq88) qq375 qq737 (Cash.Proof.left1 _ _ _ _ _ qq738 qq739)
                                        have qq741 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204795904, 0, 4⟩) (⟨204795904, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq667) rfl
                                        have qq742 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204795904, 0, 4⟩) (⟨0, 409591808, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        have qq743 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨204795904, 0, 4⟩ qq667) (Cash.Proof.leaf ⟨0, 409591808, 4⟩ qq327)
                                        have qq744 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq740)) (Cash.Proof.mulL _ _ _ _ _ _ qq741 qq742 qq743)
                                        have qq745 := @Cash.Proof.cLeaf ℝ qq6 qq667 (⟨0, 204795904, 4⟩) (⟨204795904, 0, 4⟩) rfl
                                        have qq746 := @Cash.Proof.left1 ℝ _ qq729 qq675 (Cash.Proof.leaf ⟨204795904, 0, 4⟩ qq667) Cash.Proof.z qq729 qq745 (@Cash.Proof.azr ℝ qq6 qq729)
                                        have qq747 := Cash.Proof.left0 _ _ _ _ _ qq746 (@Cash.Proof.aj ℝ qq6 qq729 qq695)
                                        have qq748 := @Cash.Proof.aLeaf ℝ qq6 qq327 (⟨0, 25599488, 4⟩) (⟨0, 409591808, 4⟩) (⟨0, 435191296, 4⟩) rfl
                                        let qq749 := Cash.Proof.leaf ⟨0, 435191296, 4⟩ qq327
                                        have qq750 := Cash.Proof.left1 _ _ _ _ _ qq748 (@Cash.Proof.aj ℝ qq6 qq718 qq749)
                                        let qq751 := Cash.Proof.node qq729 qq695
                                        let qq752 := Cash.Proof.node qq718 qq749
                                        have qq753 := Cash.Proof.both _ _ _ _ _ _ _ qq747 qq750 (@Cash.Proof.aj ℝ qq6 qq751 qq752)
                                        have qq754 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq751 qq752) qq664
                                        have qq755 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq736 qq744 (Cash.Proof.left0 _ _ _ _ _ qq753 qq754)
                                        let qq756 := Cash.Proof.node qq629 (Cash.Proof.leaf ⟨31999360000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let qq757 := Cash.Proof.node qq756 qq729
                                        have qq758 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq756 qq729) (@Cash.Proof.aj ℝ qq6 qq757 qq695)
                                        have qq759 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 7960672783360000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq749
                                        let qq760 := Cash.Proof.node qq749 (Cash.Proof.leaf ⟨0, 7960672783360000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq761 := Cash.Proof.right1 _ _ _ _ _ qq759 (@Cash.Proof.aj ℝ qq6 qq718 qq760)
                                        let qq762 := Cash.Proof.node qq718 qq760
                                        have qq763 := Cash.Proof.left1 _ _ _ _ _ qq761 (@Cash.Proof.aj ℝ qq6 qq630 qq762)
                                        let qq764 := Cash.Proof.node qq757 qq695
                                        let qq765 := Cash.Proof.node qq630 qq762
                                        have qq766 := Cash.Proof.both _ _ _ _ _ _ _ qq758 qq763 (@Cash.Proof.aj ℝ qq6 qq764 qq765)
                                        have qq767 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq764 qq765) (Cash.Proof.node qq632 qq664)
                                        have qq768 := Cash.Proof.both _ _ _ _ _ _ _ qq766 (@Cash.Proof.aj ℝ qq6 qq632 qq664) qq767
                                        have qq769 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq653 qq755 qq768
                                        have qq770 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq111
                                        have qq771 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq109
                                        let qq772 := Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps
                                        have qq773 := @Cash.Proof.aLeaf ℝ qq6 qq772 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq774 := @Cash.Proof.cLeaf ℝ qq6 qq772 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq775 := Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps
                                        let qq776 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq775
                                        have qq777 := Cash.Proof.left1 _ _ _ _ _ qq774 (@Cash.Proof.azr ℝ qq6 qq776)
                                        have qq778 := Cash.L.sqLinked _ _ _ _ _ _ qq770 qq771 qq293 qq773 qq777
                                        have qq779 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6399872000, 0, 0⟩) (⟨6399872000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq775) (@Eq.refl Bool true)
                                        have qq780 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6399872000, 0, 0⟩) (⟨0, 12799744000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq772) (@Eq.refl Bool true)
                                        let qq781 := Cash.Proof.leaf ⟨6399872000, 0, 0⟩ qq775
                                        let qq782 := Cash.Proof.leaf ⟨0, 12799744000, 0⟩ qq772
                                        have qq783 := Cash.Proof.mulL _ _ _ _ _ _ qq779 qq780 (@Cash.Proof.aj ℝ qq6 qq781 qq782)
                                        have qq784 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq778)) qq783
                                        let qq785 := Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps
                                        have qq786 := @Cash.Proof.aLeaf ℝ qq6 qq785 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq787 := @Cash.Proof.cLeaf ℝ qq6 qq785 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq788 := @Cash.Proof.left1 ℝ _ qq683 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq785) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq785) Cash.Proof.z qq683 qq787 (@Cash.Proof.azr ℝ qq6 qq683)
                                        have qq789 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) qq385 qq786 qq788
                                        have qq790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25599488, 0, 4⟩) (⟨25599488, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq681) rfl
                                        have qq791 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25599488, 0, 4⟩) (⟨0, 51198976, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq785) (@Eq.refl Bool true)
                                        let qq792 := Cash.Proof.leaf ⟨25599488, 0, 4⟩ qq681
                                        let qq793 := Cash.Proof.leaf ⟨0, 51198976, 4⟩ qq785
                                        have qq794 := Cash.Proof.mulL _ _ _ _ _ _ qq790 qq791 (@Cash.Proof.aj ℝ qq6 qq792 qq793)
                                        have qq795 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq789)) qq794
                                        have qq796 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq143
                                        have qq797 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq141
                                        let qq798 := Cash.Proof.pre (Cash.L.Lg qq143) 1 Cash.Proof.eps
                                        have qq799 := @Cash.Proof.aLeaf ℝ qq6 qq798 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq800 := @Cash.Proof.cLeaf ℝ qq6 qq798 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq801 := Cash.Proof.pre (Cash.L.Lg qq141) 1 Cash.Proof.eps
                                        let qq802 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq801
                                        have qq803 := Cash.Proof.left1 _ _ _ _ _ qq800 (@Cash.Proof.azr ℝ qq6 qq802)
                                        have qq804 := Cash.L.sqLinked _ _ _ _ _ _ qq796 qq797 qq206 qq799 qq803
                                        have qq805 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨7999840000000, 0, 0⟩) (⟨7999840000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq801) (@Eq.refl Bool true)
                                        have qq806 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨7999840000000, 0, 0⟩) (⟨0, 15999680000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq798) (@Eq.refl Bool true)
                                        let qq807 := Cash.Proof.leaf ⟨7999840000000, 0, 0⟩ qq801
                                        have qq808 := @Cash.Proof.aj ℝ qq6 qq807 (Cash.Proof.leaf ⟨0, 15999680000000, 0⟩ qq798)
                                        have qq809 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq804)) (Cash.Proof.mulL _ _ _ _ _ _ qq805 qq806 qq808)
                                        have qq810 := Cash.Proof.hadd _ _ _ _ _ qq795 qq809 (@Cash.Proof.left0 ℝ _ qq792 qq793 _ _ _ (@Cash.Proof.right0 ℝ _ qq807 _ qq792 _ _ (@Cash.Proof.aj ℝ _ qq792 qq807) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.aj ℝ _ _ qq793))
                                        have qq811 := @Cash.Proof.aLeaf ℝ qq6 qq184 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq812 := @Cash.Proof.cLeaf ℝ qq6 qq184 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq813 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq798)
                                        have qq814 := Cash.L.sqLinked _ _ _ _ _ _ qq147 qq796 qq204 qq811 (Cash.Proof.left1 _ _ _ _ _ qq812 qq813)
                                        have qq815 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨15999680000000, 0, 0⟩) (⟨15999680000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq798) rfl
                                        have qq816 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨15999680000000, 0, 0⟩) (⟨0, 31999360000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq184) rfl
                                        let qq817 := Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ qq184
                                        have qq818 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨15999680000000, 0, 0⟩ qq798) qq817
                                        have qq819 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq814)) (Cash.Proof.mulL _ _ _ _ _ _ qq815 qq816 qq818)
                                        have qq820 := @Cash.Proof.cLeaf ℝ qq6 qq798 (⟨0, 15999680000000, 0⟩) (⟨15999680000000, 0, 0⟩) rfl
                                        let qq821 := Cash.Proof.node qq792 qq807
                                        have qq822 := Cash.Proof.left1 _ _ _ _ _ qq820 (@Cash.Proof.azr ℝ qq6 qq821)
                                        have qq823 := Cash.Proof.right0 _ _ _ _ _ qq822 (@Cash.Proof.aj ℝ qq6 qq821 qq817)
                                        have qq824 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq821 qq817) qq793
                                        have qq825 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq810 qq819 (Cash.Proof.left0 _ _ _ _ _ qq823 qq824)
                                        have qq826 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq103
                                        have qq827 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq101
                                        let qq828 := Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps
                                        have qq829 := @Cash.Proof.aLeaf ℝ qq6 qq828 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq830 := @Cash.Proof.cLeaf ℝ qq6 qq828 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq831 := Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps
                                        let qq832 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq831
                                        have qq833 := Cash.Proof.left1 _ _ _ _ _ qq830 (@Cash.Proof.azr ℝ qq6 qq832)
                                        have qq834 := Cash.L.sqLinked _ _ _ _ _ _ qq826 qq827 qq304 qq829 qq833
                                        have qq835 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨799984000, 0, 0⟩) (⟨799984000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq831) (@Eq.refl Bool true)
                                        have qq836 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨799984000, 0, 0⟩) (⟨0, 1599968000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq828) (@Eq.refl Bool true)
                                        let qq837 := Cash.Proof.leaf ⟨799984000, 0, 0⟩ qq831
                                        let qq838 := Cash.Proof.leaf ⟨0, 1599968000, 0⟩ qq828
                                        have qq839 := Cash.Proof.mulL _ _ _ _ _ _ qq835 qq836 (@Cash.Proof.aj ℝ qq6 qq837 qq838)
                                        have qq840 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq834)) qq839
                                        let qq841 := Cash.Proof.pre (Cash.L.Lg qq45) 1 Cash.Proof.eps
                                        have qq842 := @Cash.Proof.aLeaf ℝ qq6 qq841 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq843 := @Cash.Proof.cLeaf ℝ qq6 qq841 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq844 := Cash.Proof.pre (Cash.L.Lg qq43) 1 Cash.Proof.eps
                                        let qq845 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq844
                                        have qq846 := Cash.Proof.left1 _ _ _ _ _ qq843 (@Cash.Proof.azr ℝ qq6 qq845)
                                        have qq847 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq45) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq43) qq490 qq842 qq846
                                        have qq848 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq844) (@Eq.refl Bool true)
                                        have qq849 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq841) (@Eq.refl Bool true)
                                        let qq850 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq844
                                        let qq851 := Cash.Proof.leaf ⟨0, 2048, 0⟩ qq841
                                        have qq852 := Cash.Proof.mulL _ _ _ _ _ _ qq848 qq849 (@Cash.Proof.aj ℝ qq6 qq850 qq851)
                                        have qq853 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq847)) qq852
                                        have qq854 := Cash.Proof.hadd _ _ _ _ _ qq840 qq853 (@Cash.Proof.both ℝ _ qq837 qq838 qq850 qq851 _ _ _ (@Cash.Proof.aj ℝ _ qq837 qq850) (@Cash.Proof.ajs ℝ _ qq838 qq851) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq855 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq825 qq854 (@Cash.Proof.both ℝ _ _ qq793 _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq821 qq817 _ _ _ (@Cash.Proof.aj ℝ _ qq821 _)
                                          (@Cash.Proof.aj ℝ _ _ qq817)) (@Cash.Proof.aj ℝ _ qq793 _) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq856 := Cash.Proof.node qq837 qq850
                                        let qq857 := Cash.Proof.node qq821 qq856
                                        let qq858 := Cash.Proof.node qq781 qq857
                                        have qq859 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq781 qq857) (@Cash.Proof.aj ℝ qq6 qq858 qq817)
                                        let qq860 := Cash.Proof.node qq838 qq782
                                        have qq861 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq782 qq838) (@Cash.Proof.aj ℝ qq6 qq851 qq860)
                                        let qq862 := Cash.Proof.node qq851 qq860
                                        have qq863 := Cash.Proof.right1 _ _ _ _ _ qq861 (@Cash.Proof.aj ℝ qq6 qq793 qq862)
                                        have qq864 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq858 qq817) (Cash.Proof.node qq793 qq862)
                                        have qq865 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq784 qq855 (Cash.Proof.both _ _ _ _ _ _ _ qq859 qq863 qq864)
                                        have qq866 := @Cash.Proof.cLeaf ℝ qq6 qq681 (⟨0, 25599488, 4⟩) (⟨25599488, 0, 4⟩) rfl
                                        have qq867 := @Cash.Proof.right0 ℝ _ qq792 qq807 qq695 Cash.Proof.z qq807 qq866 (@Cash.Proof.azl ℝ qq6 qq807)
                                        let qq868 := Cash.Proof.node qq807 qq856
                                        have qq869 := @Cash.Proof.right0 ℝ _ qq821 qq856 qq695 qq807 qq868 qq867 (@Cash.Proof.aj ℝ qq6 qq807 qq856)
                                        have qq870 := Cash.Proof.right1 _ _ _ _ _ qq869 (@Cash.Proof.aj ℝ qq6 qq781 qq868)
                                        let qq871 := Cash.Proof.node qq781 qq868
                                        have qq872 := Cash.Proof.left1 _ _ _ _ _ qq870 (@Cash.Proof.aj ℝ qq6 qq757 qq871)
                                        let qq873 := Cash.Proof.node qq749 qq817
                                        have qq874 := @Cash.Proof.aj ℝ qq6 qq873 (Cash.Proof.leaf ⟨0, 7960672783360000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq875 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq749 qq817) qq874
                                        let qq876 := Cash.Proof.node qq873 (Cash.Proof.leaf ⟨0, 7960672783360000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq877 := Cash.Proof.left1 _ _ _ _ _ qq875 (@Cash.Proof.aj ℝ qq6 qq718 qq876)
                                        let qq878 := Cash.Proof.node qq718 qq876
                                        have qq879 := Cash.Proof.left1 _ _ _ _ _ qq877 (@Cash.Proof.aj ℝ qq6 qq630 qq878)
                                        have qq880 := Cash.Proof.both _ _ _ _ _ _ _ qq872 qq879 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq881 := Cash.Proof.node qq664 qq851
                                        have qq882 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq664 qq851) (@Cash.Proof.aj ℝ qq6 qq881 qq860)
                                        let qq883 := Cash.Proof.node qq793 qq632
                                        let qq884 := Cash.Proof.node qq881 qq860
                                        have qq885 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq632 qq793) qq882 (@Cash.Proof.aj ℝ qq6 qq883 qq884)
                                        have qq886 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node qq757 qq871) (Cash.Proof.node qq630 qq878)) (Cash.Proof.node qq883 qq884)
                                        have qq887 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq769 qq865 (Cash.Proof.both _ _ _ _ _ _ _ qq880 qq885 qq886)
                                        have qq888 := @Cash.Proof.cLeaf ℝ qq6 qq589 (⟨0, 102397952, 4⟩) (⟨102397952, 0, 4⟩) rfl
                                        have qq889 := @Cash.Proof.right0 ℝ _ qq674 qq694 qq599 Cash.Proof.z qq694 qq888 (@Cash.Proof.azl ℝ qq6 qq694)
                                        let qq890 := Cash.Proof.node qq694 qq717
                                        have qq891 := @Cash.Proof.right0 ℝ _ qq700 qq717 qq599 qq694 qq890 qq889 (@Cash.Proof.aj ℝ qq6 qq694 qq717)
                                        have qq892 := Cash.Proof.right1 _ _ _ _ _ qq891 (@Cash.Proof.aj ℝ qq6 qq663 qq890)
                                        let qq893 := Cash.Proof.node qq663 qq890
                                        have qq894 := Cash.Proof.right1 _ _ _ _ _ qq892 (@Cash.Proof.aj ℝ qq6 qq756 qq893)
                                        let qq895 := Cash.Proof.node qq756 qq893
                                        have qq896 := Cash.Proof.right0 _ _ _ _ _ qq894 (@Cash.Proof.aj ℝ qq6 qq895 qq871)
                                        let qq897 := Cash.Proof.node qq895 qq871
                                        have qq898 := Cash.Proof.left1 _ _ _ _ _ qq896 (@Cash.Proof.aj ℝ qq6 qq603 qq897)
                                        have qq899 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 789435596608255280640000000, 17856⟩)
                                          (⟨0, 7960672783360000000, 17856⟩) (⟨0, 789435604568928064000000000, 17856⟩) rfl
                                        have qq900 := @Cash.Proof.aj ℝ qq6 qq873 (Cash.Proof.leaf ⟨0, 789435604568928064000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let qq901 := Cash.Proof.node qq873 (Cash.Proof.leaf ⟨0, 789435604568928064000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq902 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq899 qq900) (@Cash.Proof.aj ℝ qq6 qq718 qq901)
                                        let qq903 := Cash.Proof.node qq630 qq571
                                        let qq904 := Cash.Proof.node qq718 qq901
                                        have qq905 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq571 qq630) qq902 (@Cash.Proof.aj ℝ qq6 qq903 qq904)
                                        have qq906 := Cash.Proof.both _ _ _ _ _ _ _ qq898 qq905 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq907 := Cash.Proof.node qq585 qq883
                                        have qq908 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq585 qq883) (@Cash.Proof.aj ℝ qq6 qq907 qq884)
                                        have qq909 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node qq603 qq897) (Cash.Proof.node qq903 qq904)) (Cash.Proof.node qq907 qq884)
                                        have qq910 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq609 qq887 (Cash.Proof.both _ _ _ _ _ _ _ qq906 qq908 qq909)
                                        let qq911 := Cash.Proof.pre (Cash.L.Lg qq27) 1 Cash.Proof.eps
                                        have qq912 := @Cash.Proof.aLeaf ℝ qq6 qq911 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq913 := @Cash.Proof.cLeaf ℝ qq6 qq911 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq914 := Cash.Proof.pre (Cash.L.Lg qq25) 1 Cash.Proof.eps
                                        let qq915 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq914
                                        have qq916 := Cash.Proof.left1 _ _ _ _ _ qq913 (@Cash.Proof.azr ℝ qq6 qq915)
                                        have qq917 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq27) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq25) qq512 qq912 qq916
                                        have qq918 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq914) (@Eq.refl Bool true)
                                        have qq919 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq911) (@Eq.refl Bool true)
                                        let qq920 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq914
                                        let qq921 := Cash.Proof.leaf ⟨0, 32, 0⟩ qq911
                                        have qq922 := Cash.Proof.mulL _ _ _ _ _ _ qq918 qq919 (@Cash.Proof.aj ℝ qq6 qq920 qq921)
                                        have qq923 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq917)) qq922
                                        let qq925 := qq7⁻¹
                                        let qq926 := Cash.Proof.pre (Real.log qq925) 1 Cash.Proof.eps
                                        let qq927 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq926
                                        let qq928 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 5 Cash.Proof.eps)
                                        let qq929 := Cash.Proof.pre (Cash.L.Lg qq928) 1 Cash.Proof.eps
                                        let qq930 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq929
                                        have qq931 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq928
                                        let qq933 := Cash.Proof.pre qq925 1 Cash.Proof.eps
                                        have qq934 := And.right (And.right (@Cash.Rules.inv_rule ℝ qq6 qq7))
                                        have qq942 := fun (qq939 : qq7 ≤ 0) => have qq940 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ qq7 _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.normNeg ℝ _ qq7 _ _
                                          (@Cash.Proof.normAtom ℝ qq6 qq7) qq438) (@Cash.Proof.azl ℝ _ _)) qq939 :); have qq941 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ qq940) (@Cash.L.negD ℝ _ _ _ 1 qq438 (Cash.L.refute _ _ qq448)) :);
                                          (Cash.L.botD _ qq941 :)
                                        have qq943 := fun (qq932 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ qq933) 6) => have qq938 := (fun (qq935 : 0 < qq7⁻¹) => have qq936 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _
                                          (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.invOther ℝ _ qq7 qq7 _ _ (@Cash.Proof.normAtom ℝ qq6 qq7) (@Cash.Proof.normAtom ℝ qq6 qq7) (@Cash.Proof.normAtom ℝ _ qq925))
                                          (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq935 :); have qq937 := (Cash.L.intersect _ 1 _
                                          (Cash.L.packD _ _ qq936) qq932 :); (Cash.L.botD _ qq937 :) :); (Or.elim (And.left qq934) qq938 qq942 :)
                                        have qq944 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq3)
                                        have qq945 := Cash.Proof.preB qq3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq946 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq945 rfl
                                        have qq947 := Cash.Proof.preB qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq948 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq947 rfl
                                        have qq949 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq944 qq946) qq948
                                        have qq950 := Cash.Proof.preB qq3 _ _ _ 4 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
                                        have qq951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq950 rfl
                                        have qq952 := Cash.Proof.powSucc _ _ _ _ _ qq949 (@Cash.Proof.normAtom ℝ qq6 qq3) qq951
                                        have qq953 := @Cash.Proof.cLeaf ℝ qq6 qq933 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq954 := @Cash.Proof.normNeg ℝ _ qq925 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq933) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq933) (@Cash.Proof.normAtom ℝ qq6 qq925) qq953
                                        have qq955 := @Cash.Proof.aj ℝ qq6 qq928 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq933)
                                        have qq957 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq925) (@Cash.Proof.normAtom ℝ _ _)
                                        have qq958 := @Cash.Proof.cLeaf ℝ qq6 qq933 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq959 := @Cash.Proof.left1 ℝ _ qq928 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq933) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq933) Cash.Proof.z qq928 qq958 (@Cash.Proof.azr ℝ qq6 qq928)
                                        have qq960 := @Cash.Proof.cLeaf ℝ qq6 qq926 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq961 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq929
                                        have qq962 := Cash.Proof.left0 _ _ _ _ _ qq960 (@Cash.Proof.azl ℝ qq6 qq961)
                                        have qq963 := @Cash.Proof.cLeaf ℝ qq6 qq926 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq964 := @Cash.Proof.cLeaf ℝ qq6 qq929 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq965 := Cash.Proof.both _ _ _ _ _ _ _ qq963 qq964 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq970 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq926) rfl
                                        have qq971 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq929) rfl
                                        have qq972 := Cash.Proof.mulL _ _ _ _ _ _ qq970 qq971 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq975 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq123
                                        have qq976 := @Cash.Proof.aLeaf ℝ qq6 qq711 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq977 := @Cash.Proof.cLeaf ℝ qq6 qq711 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq978 := Cash.Proof.pre (Cash.L.Lg qq123) 1 Cash.Proof.eps
                                        let qq979 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq978
                                        have qq980 := Cash.Proof.left0 _ _ _ _ _ qq977 (@Cash.Proof.azl ℝ qq6 qq979)
                                        have qq981 := Cash.L.sqLinked _ _ _ _ _ _ qq707 qq975 qq276 qq976 qq980
                                        have qq982 := @Cash.Proof.cLeaf ℝ qq6 qq978 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq983 := Cash.Proof.both _ _ _ _ _ _ _ qq977 qq982 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq984 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq711) rfl
                                        have qq985 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq978) rfl
                                        let qq986 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq978
                                        have qq987 := Cash.Proof.mulL _ _ _ _ _ _ qq984 qq985 (@Cash.Proof.aj ℝ qq6 qq712 qq986)
                                        have qq988 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq987 (Cash.L.negD _ _ 4 qq983 (Cash.L.packD _ _ qq981))
                                        have qq989 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq712 qq986) Cash.Proof.Kind.eq qq988
                                        have qq990 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204795904000, 0⟩) (⟨0, 204795904000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq711) rfl
                                        have qq991 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 204795904000, 0⟩) (⟨102397952000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq978) rfl
                                        let qq992 := Cash.Proof.leaf ⟨0, 204795904000, 0⟩ qq711
                                        let qq993 := Cash.Proof.leaf ⟨102397952000, 0, 0⟩ qq978
                                        have qq994 := Cash.Proof.mulL _ _ _ _ _ _ qq990 qq991 (@Cash.Proof.aj ℝ qq6 qq992 qq993)
                                        let qq995 := Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps
                                        have qq996 := @Cash.Proof.aLeaf ℝ qq6 qq995 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq997 := @Cash.Proof.cLeaf ℝ qq6 qq995 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq998 := @Cash.Proof.left1 ℝ _ qq333 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq995) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq995) Cash.Proof.z qq333 qq997 (@Cash.Proof.azr ℝ qq6 qq333)
                                        have qq999 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq97) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq95) qq311 qq996 qq998
                                        have qq1000 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99998000, 0, 0⟩) (⟨99998000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq325) rfl
                                        have qq1001 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨99998000, 0, 0⟩) (⟨0, 199996000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq995) (@Eq.refl Bool true)
                                        let qq1002 := Cash.Proof.leaf ⟨99998000, 0, 0⟩ qq325
                                        let qq1003 := Cash.Proof.leaf ⟨0, 199996000, 0⟩ qq995
                                        have qq1004 := Cash.Proof.mulL _ _ _ _ _ _ qq1000 qq1001 (@Cash.Proof.aj ℝ qq6 qq1002 qq1003)
                                        have qq1005 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq999)) qq1004
                                        have qq1008 := fun (qq1006 : Cash.L.D qq232 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq131 qq225 qq226 qq231 _ _ 5 _ (@Cash.L.topD ℝ qq6 qq130) (Cash.L.refute _ _ qq201) qq224 qq1006 rfl
                                        have qq1009 := @Cash.L.unpackD ℝ qq6 qq232 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1008)
                                        have qq1010 := @Cash.Proof.hpos ℝ qq6 (⟨999980000000, 0, 0⟩) rfl
                                        have qq1011 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨999980000000, 0, 0⟩) (⟨999980000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        have qq1012 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨999980000000, 0, 0⟩) (⟨0, 999980000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq227) rfl
                                        have qq1013 := Cash.Proof.mulL _ _ _ _ _ _ qq1011 qq1012 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1014 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1005 (Cash.Proof.hmul _ _ _ _ _ qq1009 qq1010 qq1013) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq1002 qq1003 _ _ _
                                          (@Cash.Proof.aj ℝ _ qq1002 _) (@Cash.Proof.aj ℝ _ _ qq1003)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1015 := Cash.Proof.node qq1002 (Cash.Proof.leaf ⟨999980000000, 0, 0⟩ qq229)
                                        let qq1016 := Cash.Proof.node qq993 qq1015
                                        have qq1017 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq993 qq1015) (@Cash.Proof.aj ℝ qq6 qq1016 qq1003)
                                        let qq1018 := Cash.Proof.node qq1016 qq1003
                                        have qq1019 := Cash.Proof.left1 _ _ _ _ _ qq1017 (@Cash.Proof.aj ℝ qq6 qq992 qq1018)
                                        let qq1020 := Cash.Proof.leaf ⟨0, 999980000000, 0⟩ qq227
                                        have qq1021 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq992 qq1018) qq1020
                                        have qq1022 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq989 qq994) qq1014 (Cash.Proof.right0 _ _ _ _ _ qq1019 qq1021)
                                        let qq1023 := Cash.Proof.pre (Cash.L.Lg qq17) 1 Cash.Proof.eps
                                        have qq1024 := @Cash.Proof.aLeaf ℝ qq6 qq1023 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1025 := @Cash.Proof.cLeaf ℝ qq6 qq1023 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1026 := Cash.Proof.leaf ⟨0, 2, 0⟩ qq1023
                                        let qq1027 := Cash.Proof.leaf ⟨2, 0, 0⟩ qq1023
                                        have qq1028 := @Cash.Proof.left1 ℝ _ qq11 qq1026 qq1027 Cash.Proof.z qq11 qq1025 (@Cash.Proof.azr ℝ qq6 qq11)
                                        have qq1029 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq17) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq9) qq525 qq1024 qq1028
                                        have qq1030 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq139
                                        have qq1031 := @Cash.Proof.aLeaf ℝ qq6 qq801 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1032 := @Cash.Proof.cLeaf ℝ qq6 qq801 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1033 := Cash.Proof.pre (Cash.L.Lg qq139) 1 Cash.Proof.eps
                                        let qq1034 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1033
                                        have qq1035 := Cash.Proof.left0 _ _ _ _ _ qq1032 (@Cash.Proof.azl ℝ qq6 qq1034)
                                        have qq1036 := Cash.L.sqLinked _ _ _ _ _ _ qq797 qq1030 qq209 qq1031 qq1035
                                        have qq1037 := @Cash.Proof.cLeaf ℝ qq6 qq1033 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1038 := Cash.Proof.both _ _ _ _ _ _ _ qq1032 qq1037 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1039 := Cash.L.negD _ _ 4 qq1038 (Cash.L.packD _ _ qq1036)
                                        have qq1040 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq801) rfl
                                        have qq1041 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1033) rfl
                                        let qq1042 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1033
                                        have qq1043 := Cash.Proof.mulL _ _ _ _ _ _ qq1040 qq1041 (@Cash.Proof.aj ℝ qq6 qq802 qq1042)
                                        have qq1044 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1043 qq1039
                                        have qq1045 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq802 qq1042) Cash.Proof.Kind.eq qq1044
                                        have qq1046 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 7999840000000, 0⟩) (⟨0, 7999840000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq801) rfl
                                        have qq1047 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 7999840000000, 0⟩) (⟨3999920000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1033) rfl
                                        let qq1048 := Cash.Proof.leaf ⟨0, 7999840000000, 0⟩ qq801
                                        let qq1049 := Cash.Proof.leaf ⟨3999920000000, 0, 0⟩ qq1033
                                        have qq1050 := Cash.Proof.mulL _ _ _ _ _ _ qq1046 qq1047 (@Cash.Proof.aj ℝ qq6 qq1048 qq1049)
                                        have qq1051 := Cash.Proof.hadd _ _ _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1029)) (Cash.Proof.heqMul _ _ _ qq1045 qq1050) (@Cash.Proof.right1 ℝ _ qq1048 qq1049 _ _ _
                                          (@Cash.Proof.left0 ℝ _ qq11 qq1026 qq1049 _ _ (@Cash.Proof.aj ℝ _ qq11 qq1049) (@Cash.Proof.aj ℝ _ _ qq1026)) (@Cash.Proof.aj ℝ _ qq1048 _))
                                        have qq1052 := @Cash.Proof.aLeaf ℝ qq6 qq775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1053 := @Cash.Proof.cLeaf ℝ qq6 qq775 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1054 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq561)
                                        have qq1055 := Cash.L.sqLinked _ _ _ _ _ _ qq771 qq559 qq296 qq1052 (Cash.Proof.left0 _ _ _ _ _ qq1053 qq1054)
                                        have qq1056 := @Cash.Proof.cLeaf ℝ qq6 qq561 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1057 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq775) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq561) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq775) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq561) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1053 qq1056 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1058 := Cash.L.negD _ _ 4 qq1057 (Cash.L.packD _ _ qq1055)
                                        have qq1059 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq775) rfl
                                        have qq1060 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq561) rfl
                                        let qq1061 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq561
                                        have qq1062 := Cash.Proof.mulL _ _ _ _ _ _ qq1059 qq1060 (@Cash.Proof.aj ℝ qq6 qq776 qq1061)
                                        have qq1063 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1062 qq1058
                                        have qq1064 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq776 qq1061) Cash.Proof.Kind.eq qq1063
                                        have qq1065 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6399872000, 0⟩) (⟨0, 6399872000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq775) rfl
                                        have qq1066 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6399872000, 0⟩) (⟨3199936000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq561) rfl
                                        let qq1067 := Cash.Proof.leaf ⟨0, 6399872000, 0⟩ qq775
                                        let qq1068 := Cash.Proof.leaf ⟨3199936000, 0, 0⟩ qq561
                                        have qq1069 := Cash.Proof.mulL _ _ _ _ _ _ qq1065 qq1066 (@Cash.Proof.aj ℝ qq6 qq1067 qq1068)
                                        have qq1070 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1051 (Cash.Proof.heqMul _ _ _ qq1064 qq1069) (@Cash.Proof.both ℝ _ qq1048 _ qq1067 qq1068 _ _ _ (@Cash.Proof.ajs ℝ _ qq1048 qq1067)
                                          (@Cash.Proof.left0 ℝ _ _ qq1026 qq1068 _ _ (@Cash.Proof.aj ℝ _ _ qq1068) (@Cash.Proof.aj ℝ _ _ qq1026)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1071 := Cash.Proof.node qq1067 qq1048
                                        let qq1072 := Cash.Proof.node qq11 qq1049
                                        let qq1073 := Cash.Proof.node qq1072 qq1068
                                        let qq1074 := Cash.Proof.node qq1016 qq1073
                                        let qq1075 := Cash.Proof.node qq1003 qq1026
                                        have qq1076 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1016 qq1073) (@Cash.Proof.aj ℝ qq6 qq1003 qq1026) (@Cash.Proof.aj ℝ qq6 qq1074 qq1075)
                                        let qq1077 := Cash.Proof.node qq992 qq1071
                                        let qq1078 := Cash.Proof.node qq1074 qq1075
                                        have qq1079 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq992 qq1071) qq1076 (@Cash.Proof.aj ℝ qq6 qq1077 qq1078)
                                        have qq1080 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1077 qq1078) qq1020
                                        have qq1081 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1022 qq1070 (Cash.Proof.left0 _ _ _ _ _ qq1079 qq1080)
                                        let qq1082 := Cash.Proof.node qq920 (Cash.Proof.leaf ⟨0, 1, 4⟩ qq926)
                                        let qq1083 := Cash.Proof.node qq1082 qq1074
                                        have qq1084 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1082 qq1074) (@Cash.Proof.aj ℝ qq6 qq1083 qq921)
                                        let qq1085 := Cash.Proof.node qq1083 qq921
                                        have qq1086 := Cash.Proof.right0 _ _ _ _ _ qq1084 (@Cash.Proof.aj ℝ qq6 qq1085 qq1075)
                                        let qq1087 := Cash.Proof.node qq1085 qq1075
                                        have qq1088 := Cash.Proof.right1 _ _ _ _ _ qq1086 (@Cash.Proof.aj ℝ qq6 qq1077 qq1087)
                                        let qq1089 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq929
                                        have qq1090 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1077 qq1087) (Cash.Proof.node qq1020 qq1089)
                                        have qq1091 := Cash.Proof.both _ _ _ _ _ _ _ qq1088 (@Cash.Proof.ajs ℝ qq6 qq1089 qq1020) qq1090
                                        let qq1093 := Cash.Proof.pre (Cash.L.Lg qq21) 1 Cash.Proof.eps
                                        have qq1094 := @Cash.Proof.aLeaf ℝ qq6 qq1093 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1095 := @Cash.Proof.cLeaf ℝ qq6 qq1093 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1096 := Cash.Proof.pre (Cash.L.Lg qq19) 1 Cash.Proof.eps
                                        let qq1097 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1096
                                        have qq1098 := Cash.Proof.left1 _ _ _ _ _ qq1095 (@Cash.Proof.azr ℝ qq6 qq1097)
                                        have qq1099 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq21) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq19) qq520 qq1094 qq1098
                                        have qq1100 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1096) (@Eq.refl Bool true)
                                        have qq1101 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1093) (@Eq.refl Bool true)
                                        let qq1102 := Cash.Proof.leaf ⟨4, 0, 0⟩ qq1096
                                        let qq1103 := Cash.Proof.leaf ⟨0, 8, 0⟩ qq1093
                                        have qq1104 := Cash.Proof.mulL _ _ _ _ _ _ qq1100 qq1101 (@Cash.Proof.aj ℝ qq6 qq1102 qq1103)
                                        have qq1105 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1099)) qq1104
                                        have qq1106 := @Cash.Proof.aLeaf ℝ qq6 qq831 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1107 := @Cash.Proof.cLeaf ℝ qq6 qq831 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1108 := Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps
                                        let qq1109 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1108
                                        have qq1110 := Cash.Proof.left0 _ _ _ _ _ qq1107 (@Cash.Proof.azl ℝ qq6 qq1109)
                                        have qq1111 := Cash.L.sqLinked _ _ _ _ _ _ qq827 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq99) qq306 qq1106 qq1110
                                        have qq1112 := @Cash.Proof.cLeaf ℝ qq6 qq1108 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1113 := Cash.Proof.both _ _ _ _ _ _ _ qq1107 qq1112 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1114 := Cash.L.negD _ _ 4 qq1113 (Cash.L.packD _ _ qq1111)
                                        have qq1115 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq831) rfl
                                        have qq1116 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1108) rfl
                                        let qq1117 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1108
                                        have qq1118 := Cash.Proof.mulL _ _ _ _ _ _ qq1115 qq1116 (@Cash.Proof.aj ℝ qq6 qq832 qq1117)
                                        have qq1119 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1118 qq1114
                                        have qq1120 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq832 qq1117) Cash.Proof.Kind.eq qq1119
                                        have qq1121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 799984000, 0⟩) (⟨0, 799984000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq831) rfl
                                        have qq1122 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 799984000, 0⟩) (⟨399992000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1108) rfl
                                        let qq1123 := Cash.Proof.leaf ⟨0, 799984000, 0⟩ qq831
                                        let qq1124 := Cash.Proof.leaf ⟨399992000, 0, 0⟩ qq1108
                                        have qq1125 := Cash.Proof.mulL _ _ _ _ _ _ qq1121 qq1122 (@Cash.Proof.aj ℝ qq6 qq1123 qq1124)
                                        have qq1126 := Cash.Proof.hadd _ _ _ _ _ qq1105 (Cash.Proof.heqMul _ _ _ qq1120 qq1125) (@Cash.Proof.left0 ℝ _ qq1102 qq1103 _ _ _ (@Cash.Proof.right1 ℝ _ qq1123 qq1124 qq1102 _ _
                                          (@Cash.Proof.aj ℝ _ qq1102 qq1124) (@Cash.Proof.aj ℝ _ qq1123 _)) (@Cash.Proof.aj ℝ _ _ qq1103))
                                        have qq1127 := @Cash.Proof.aLeaf ℝ qq6 qq657 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1128 := @Cash.Proof.cLeaf ℝ qq6 qq657 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1129 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq911)
                                        have qq1130 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq29) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq27) qq510 qq1127 (Cash.Proof.left0 _ _ _ _ _ qq1128 qq1129)
                                        have qq1131 := @Cash.Proof.cLeaf ℝ qq6 qq911 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1132 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq657) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq911) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq657) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq911) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1128 qq1131 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1133 := Cash.L.negD _ _ 4 qq1132 (Cash.L.packD _ _ qq1130)
                                        have qq1134 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq657) rfl
                                        have qq1135 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq911) rfl
                                        let qq1136 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq911
                                        have qq1137 := Cash.Proof.mulL _ _ _ _ _ _ qq1134 qq1135 (@Cash.Proof.aj ℝ qq6 qq658 qq1136)
                                        have qq1138 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1137 qq1133
                                        have qq1139 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq658 qq1136) Cash.Proof.Kind.eq qq1138
                                        have qq1140 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq657) rfl
                                        have qq1141 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq911) rfl
                                        let qq1142 := Cash.Proof.leaf ⟨0, 64, 0⟩ qq657
                                        have qq1143 := @Cash.Proof.aj ℝ qq6 qq1142 (Cash.Proof.leaf ⟨32, 0, 0⟩ qq911)
                                        have qq1144 := Cash.Proof.heqMul _ _ _ qq1139 (Cash.Proof.mulL _ _ _ _ _ _ qq1140 qq1141 qq1143)
                                        have qq1147 := fun (qq1145 : Cash.L.D qq434 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq52)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq56) qq428 qq433 _ _ 5 _ (@Cash.L.topD ℝ qq6 qq52) (Cash.L.refute _ _ qq372) qq427 qq1145 rfl
                                        have qq1148 := @Cash.L.unpackD ℝ qq6 qq434 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq1147)
                                        have qq1149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49999, 0, 4⟩) (⟨49999, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq431) rfl
                                        have qq1150 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49999, 0, 4⟩) (⟨0, 49999, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq429) rfl
                                        have qq1151 := Cash.Proof.mulL _ _ _ _ _ _ qq1149 qq1150 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1152 := Cash.Proof.hmul _ _ _ _ _ qq1148 (@Cash.Proof.hpos ℝ qq6 (⟨49999, 0, 4⟩) rfl) qq1151
                                        let qq1153 := Cash.Proof.pre (Cash.L.Lg qq41) 1 Cash.Proof.eps
                                        have qq1154 := @Cash.Proof.aLeaf ℝ qq6 qq1153 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1155 := @Cash.Proof.cLeaf ℝ qq6 qq1153 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1156 := Cash.Proof.pre (Cash.L.Lg qq39) 1 Cash.Proof.eps
                                        let qq1157 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1156
                                        have qq1158 := Cash.Proof.left1 _ _ _ _ _ qq1155 (@Cash.Proof.azr ℝ qq6 qq1157)
                                        have qq1159 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq41) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq39) qq495 qq1154 qq1158
                                        have qq1160 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1156) (@Eq.refl Bool true)
                                        have qq1161 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨512, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1153) (@Eq.refl Bool true)
                                        let qq1162 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq1156
                                        let qq1163 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq1153
                                        have qq1164 := Cash.Proof.mulL _ _ _ _ _ _ qq1160 qq1161 (@Cash.Proof.aj ℝ qq6 qq1162 qq1163)
                                        have qq1165 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1159)) qq1164
                                        have qq1166 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1152 qq1165 (@Cash.Proof.both ℝ _ _ _ qq1162 qq1163 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1162) (@Cash.Proof.aj ℝ _ _ qq1163)
                                          (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1167 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1144 qq1166 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq1142 _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq1142 _))
                                          (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1168 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1126 qq1167 (@Cash.Proof.both ℝ _ _ qq1103 _ _ _ _ _ (@Cash.Proof.both ℝ _ qq1123 _ qq1142 _ _ _ _
                                          (@Cash.Proof.ajs ℝ _ qq1123 qq1142) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ qq1163 qq1103 _ _ (@Cash.Proof.ajs ℝ _ qq1103 qq1163) (@Cash.Proof.aj ℝ _ _ _))
                                          (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1169 := @Cash.Proof.cLeaf ℝ qq6 qq911 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
                                        let qq1170 := Cash.Proof.leaf ⟨49999, 0, 4⟩ qq431
                                        let qq1171 := Cash.Proof.node qq1170 qq1162
                                        have qq1172 := Cash.Proof.right0 _ _ _ _ _ qq1169 (@Cash.Proof.azl ℝ qq6 qq1171)
                                        let qq1173 := Cash.Proof.node qq1102 qq1124
                                        have qq1174 := Cash.Proof.right1 _ _ _ _ _ qq1172 (@Cash.Proof.aj ℝ qq6 qq1173 qq1171)
                                        let qq1175 := Cash.Proof.node qq1173 qq1171
                                        have qq1176 := Cash.Proof.left1 _ _ _ _ _ qq1174 (@Cash.Proof.aj ℝ qq6 qq1083 qq1175)
                                        let qq1177 := Cash.Proof.node qq1083 qq1175
                                        have qq1178 := Cash.Proof.left0 _ _ _ _ _ qq1176 (@Cash.Proof.aj ℝ qq6 qq1177 qq1075)
                                        let qq1179 := Cash.Proof.node qq1048 qq1123
                                        have qq1180 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1048 qq1123) (@Cash.Proof.aj ℝ qq6 qq1067 qq1179)
                                        let qq1181 := Cash.Proof.node qq1142 qq992
                                        let qq1182 := Cash.Proof.node qq1067 qq1179
                                        have qq1183 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq992 qq1142) qq1180 (@Cash.Proof.aj ℝ qq6 qq1181 qq1182)
                                        let qq1184 := Cash.Proof.node qq1181 qq1182
                                        let qq1185 := Cash.Proof.node qq1177 qq1075
                                        have qq1186 := Cash.Proof.both _ _ _ _ _ _ _ qq1183 qq1178 (@Cash.Proof.aj ℝ qq6 qq1184 qq1185)
                                        let qq1187 := Cash.Proof.leaf ⟨0, 49999, 4⟩ qq429
                                        let qq1188 := Cash.Proof.node qq1089 qq1163
                                        have qq1189 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1089 qq1163) (@Cash.Proof.aj ℝ qq6 qq1188 qq1103)
                                        let qq1190 := Cash.Proof.node qq1020 qq1187
                                        let qq1191 := Cash.Proof.node qq1188 qq1103
                                        have qq1192 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1020 qq1187) qq1189 (@Cash.Proof.aj ℝ qq6 qq1190 qq1191)
                                        have qq1193 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1184 qq1185) (Cash.Proof.node qq1190 qq1191)
                                        have qq1194 := Cash.Proof.both _ _ _ _ _ _ _ qq1186 qq1192 qq1193
                                        let qq1197 := Cash.Proof.pre (Cash.L.Lg qq37) 1 Cash.Proof.eps
                                        let qq1198 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq443
                                        let qq1199 := Cash.Proof.node (Cash.Proof.node qq1157 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1197)) qq1198
                                        have qq1200 := @Cash.Proof.cLeaf ℝ qq6 qq1156 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1201 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1197
                                        have qq1202 := Cash.Proof.left0 _ _ _ _ _ qq1200 (@Cash.Proof.azl ℝ qq6 qq1201)
                                        have qq1203 := Cash.Proof.both _ _ _ _ _ _ _ qq1202 qq444 (@Cash.Proof.azr ℝ qq6 qq1201)
                                        have qq1204 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq39) qq440 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq37) qq497
                                          (@Cash.Proof.aj ℝ qq6 qq1157 qq1198) qq1203
                                        have qq1205 := @Cash.L.weaken ℝ _ qq37 1 3 rfl (Cash.L.refute _ _ qq460)
                                        have qq1206 := @Cash.Proof.cLeaf ℝ qq6 qq443 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1207 := @Cash.Proof.cLeaf ℝ qq6 qq1156 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1208 := @Cash.Proof.cLeaf ℝ qq6 qq1197 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1209 := @Cash.Proof.both ℝ _ qq1157 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1197) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1156) qq1201 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1207 qq1208
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1210 := Cash.Proof.both _ _ _ _ _ _ _ qq1209 qq1206 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1212 := fun (qq1196 : Cash.L.D qq1199 3) => Cash.L.orClash _ _ _ _ qq1204 qq1205 (Cash.L.negD _ _ _ qq1210 qq1196)
                                        have qq1213 := @Cash.L.unpackD ℝ qq6 qq1199 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1212)
                                        have qq1214 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq1215 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1156) rfl
                                        have qq1216 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1197) rfl
                                        let qq1217 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq1156
                                        let qq1218 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq1197
                                        have qq1219 := Cash.Proof.mulL _ _ _ _ _ _ qq1215 qq1216 (@Cash.Proof.aj ℝ qq6 qq1217 qq1218)
                                        let qq1220 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq443
                                        have qq1221 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1217 qq1218) qq1220
                                        have qq1222 := Cash.Proof.heqMul _ _ _ qq1213 (Cash.Proof.mulL _ _ _ _ _ _ qq1219 qq1214 qq1221)
                                        have qq1223 := @Cash.Proof.aLeaf ℝ qq6 qq229 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1224 := @Cash.Proof.cLeaf ℝ qq6 qq229 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1225 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq708)
                                        have qq1226 := Cash.L.sqLinked _ _ _ _ _ _ qq131 qq706 qq271 qq1223 (Cash.Proof.left0 _ _ _ _ _ qq1224 qq1225)
                                        have qq1227 := @Cash.Proof.cLeaf ℝ qq6 qq708 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1228 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq229) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq708) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq229) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq708) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1224 qq1227 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1229 := Cash.L.negD _ _ 4 qq1228 (Cash.L.packD _ _ qq1226)
                                        have qq1230 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        have qq1231 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq708) rfl
                                        let qq1232 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq708
                                        have qq1233 := Cash.Proof.mulL _ _ _ _ _ _ qq1230 qq1231 (@Cash.Proof.aj ℝ qq6 qq230 qq1232)
                                        have qq1234 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1233 qq1229
                                        have qq1235 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq230 qq1232) Cash.Proof.Kind.eq qq1234
                                        have qq1236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819183616000, 0⟩) (⟨0, 819183616000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        have qq1237 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 819183616000, 0⟩) (⟨409591808000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq708) rfl
                                        let qq1238 := Cash.Proof.leaf ⟨0, 819183616000, 0⟩ qq229
                                        let qq1239 := Cash.Proof.leaf ⟨409591808000, 0, 0⟩ qq708
                                        have qq1240 := Cash.Proof.mulL _ _ _ _ _ _ qq1236 qq1237 (@Cash.Proof.aj ℝ qq6 qq1238 qq1239)
                                        let qq1241 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps)
                                        have qq1242 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq1241
                                        let qq1243 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps)
                                        have qq1244 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq1243
                                        let qq1245 := Cash.Proof.pre (Cash.L.Lg qq1241) 1 Cash.Proof.eps
                                        have qq1246 := @Cash.Proof.aLeaf ℝ qq6 qq1245 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1247 := @Cash.Proof.cLeaf ℝ qq6 qq1245 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1248 := Cash.Proof.pre (Cash.L.Lg qq1243) 1 Cash.Proof.eps
                                        let qq1249 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1248
                                        have qq1250 := Cash.Proof.left0 _ _ _ _ _ qq1247 (@Cash.Proof.azl ℝ qq6 qq1249)
                                        have qq1251 := Cash.L.sqLinked _ _ _ _ _ _ qq1242 qq1244 qq948 qq1246 qq1250
                                        have qq1252 := @Cash.Proof.cLeaf ℝ qq6 qq1248 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1253 := Cash.Proof.both _ _ _ _ _ _ _ qq1247 qq1252 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1254 := Cash.L.negD _ _ 4 qq1253 (Cash.L.packD _ _ qq1251)
                                        have qq1255 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1245) (@Eq.refl Bool true)
                                        have qq1256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1248) rfl
                                        let qq1257 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1245
                                        let qq1258 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1248
                                        have qq1259 := Cash.Proof.mulL _ _ _ _ _ _ qq1255 qq1256 (@Cash.Proof.aj ℝ qq6 qq1257 qq1258)
                                        have qq1260 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1259 qq1254
                                        have qq1261 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1257 qq1258) Cash.Proof.Kind.eq qq1260
                                        have qq1262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 4⟩) (⟨2, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1245) rfl
                                        have qq1263 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1248) rfl
                                        let qq1264 := Cash.Proof.leaf ⟨2, 0, 4⟩ qq1245
                                        let qq1265 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq1248
                                        have qq1266 := Cash.Proof.mulL _ _ _ _ _ _ qq1262 qq1263 (@Cash.Proof.aj ℝ qq6 qq1264 qq1265)
                                        have qq1267 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1235 qq1240) (Cash.Proof.heqMul _ _ _ qq1261 qq1266) (@Cash.Proof.right0 ℝ _ qq1264 qq1265 _ _ _
                                          (@Cash.Proof.left1 ℝ _ qq1238 qq1239 qq1264 _ _ (@Cash.Proof.aj ℝ _ qq1239 qq1264) (@Cash.Proof.aj ℝ _ qq1238 _)) (@Cash.Proof.aj ℝ _ _ qq1265))
                                        have qq1268 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1222 qq1267 (@Cash.Proof.both ℝ _ _ qq1220 _ qq1265 _ _ _ (@Cash.Proof.both ℝ _ qq1217 qq1218 qq1238 _ _ _ _
                                          (@Cash.Proof.ajs ℝ _ qq1217 qq1238) (@Cash.Proof.aj ℝ _ qq1218 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq1220 qq1265) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1269 := @Cash.Proof.aLeaf ℝ qq6 qq1108 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1270 := @Cash.Proof.cLeaf ℝ qq6 qq1108 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1271 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq995)
                                        have qq1272 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq99) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq97) qq309 qq1269 (Cash.Proof.left0 _ _ _ _ _ qq1270 qq1271)
                                        have qq1273 := @Cash.Proof.cLeaf ℝ qq6 qq995 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1274 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1108) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq995) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1108) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq995) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1270 qq1273 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1275 := Cash.L.negD _ _ 4 qq1274 (Cash.L.packD _ _ qq1272)
                                        have qq1276 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1108) rfl
                                        have qq1277 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq995) rfl
                                        let qq1278 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq995
                                        have qq1279 := Cash.Proof.mulL _ _ _ _ _ _ qq1276 qq1277 (@Cash.Proof.aj ℝ qq6 qq1109 qq1278)
                                        have qq1280 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1279 qq1275
                                        have qq1281 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1109 qq1278) Cash.Proof.Kind.eq qq1280
                                        have qq1282 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 399992000, 0⟩) (⟨0, 399992000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1108) rfl
                                        have qq1283 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 399992000, 0⟩) (⟨199996000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq995) rfl
                                        let qq1284 := Cash.Proof.leaf ⟨0, 399992000, 0⟩ qq1108
                                        let qq1285 := Cash.Proof.leaf ⟨199996000, 0, 0⟩ qq995
                                        have qq1286 := Cash.Proof.mulL _ _ _ _ _ _ qq1282 qq1283 (@Cash.Proof.aj ℝ qq6 qq1284 qq1285)
                                        let qq1287 := Cash.Proof.node qq1284 qq1217
                                        have qq1288 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1217 qq1284) (@Cash.Proof.aj ℝ qq6 qq1238 qq1287)
                                        let qq1289 := Cash.Proof.node qq1218 (Cash.Proof.node qq1239 qq1264)
                                        let qq1290 := Cash.Proof.node qq1238 qq1287
                                        let qq1291 := Cash.Proof.node qq1289 qq1285
                                        have qq1292 := Cash.Proof.both _ _ _ _ _ _ _ qq1288 (@Cash.Proof.aj ℝ qq6 qq1289 qq1285) (@Cash.Proof.aj ℝ qq6 qq1290 qq1291)
                                        have qq1293 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1290 qq1291) (Cash.Proof.node qq1220 qq1265)
                                        have qq1294 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1268 (Cash.Proof.heqMul _ _ _ qq1281 qq1286) (Cash.Proof.left0 _ _ _ _ _ qq1292 qq1293)
                                        have qq1297 := fun (qq1295 : Cash.L.D qq335 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq95) qq324 qq329 _ _ 5 2 (@Cash.L.topD ℝ qq6 qq91) (Cash.L.refute _ _ qq268) qq323 (@Cash.L.negD ℝ _ qq335 _ 1 qq332 qq1295) rfl
                                        have qq1298 := Cash.L.negD _ _ _ qq332 (Cash.L.refute _ _ qq1297)
                                        have qq1299 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq325) qq328) Cash.Proof.Kind.ge qq1298
                                        have qq1300 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99998000, 0, 0⟩) (⟨0, 99998000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq325) rfl
                                        have qq1301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99998000, 0, 0⟩) (⟨99998000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        have qq1302 := Cash.Proof.mulL _ _ _ _ _ _ qq1300 qq1301 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1303 := Cash.Proof.hmul _ _ _ _ _ qq1299 (@Cash.Proof.hpos ℝ qq6 (⟨99998000, 0, 0⟩) rfl) qq1302
                                        have qq1305 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1306 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
                                        let qq1307 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq184
                                        have qq1308 := Cash.Proof.left1 _ _ _ _ _ qq1306 (@Cash.Proof.azr ℝ qq6 qq1307)
                                        have qq1309 := Cash.Proof.both _ _ _ _ _ _ _ qq1305 qq1308 (@Cash.Proof.azl ℝ qq6 qq1307)
                                        have qq1311 := fun (qq1304 : Cash.L.D qq188 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq147 qq157 qq159 qq1309 _ _ _ 2 (@Cash.L.topD ℝ qq6 qq146) qq162 qq181 (Cash.L.negD _ _ _ qq187 qq1304)
                                          (@Eq.refl Bool true)
                                        have qq1312 := Cash.L.negD _ _ _ qq187 (Cash.L.refute _ _ qq1311)
                                        have qq1313 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq1307
                                          (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))) Cash.Proof.Kind.ge qq1312
                                        have qq1314 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨31999360000000, 0, 0⟩) (⟨0, 31999360000000, 0⟩) qq643 rfl
                                        have qq1315 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨31999360000000, 0, 0⟩) (⟨31999360000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq184) rfl
                                        have qq1316 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨31999360000000, 0, 0⟩) (⟨0, 191996160000000, 0⟩) qq550 rfl
                                        have qq1317 := Cash.Proof.mulL _ _ _ _ _ _ qq1315 qq1316 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1318 := Cash.Proof.leaf ⟨31999360000000, 0, 0⟩ qq184
                                        have qq1319 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node qq1318
                                          (Cash.Proof.leaf ⟨0, 191996160000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)))
                                        have qq1320 := Cash.Proof.hmul _ _ _ _ _ qq1313 qq648 (Cash.Proof.mulL _ _ _ _ _ _ qq1314 qq1317 qq1319)
                                        let qq1321 := Cash.Proof.leaf ⟨99998000, 0, 0⟩ qq327
                                        let qq1322 := Cash.Proof.node qq1321 qq1318
                                        have qq1323 := @Cash.Proof.aj ℝ qq6 qq1322 (Cash.Proof.leaf ⟨0, 191996160000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq1324 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1321 qq1318) qq1323
                                        let qq1325 := Cash.Proof.leaf ⟨0, 99998000, 0⟩ qq325
                                        let qq1326 := Cash.Proof.node qq1322 (Cash.Proof.leaf ⟨0, 191996160000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq1327 := Cash.Proof.left1 _ _ _ _ _ qq1324 (@Cash.Proof.aj ℝ qq6 qq1325 qq1326)
                                        have qq1328 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                          (Cash.Proof.node qq1325 qq1326)
                                        have qq1329 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ qq1303 qq1320 (Cash.Proof.right1 _ _ _ _ _ qq1327 qq1328)
                                        have qq1330 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
                                        have qq1331 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
                                        have qq1332 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq1333 := Cash.L.log2Lower _ _ qq148 (Cash.Proof.left0 _ _ _ _ _ qq1331 qq1332)
                                        have qq1334 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1335 := Cash.Proof.both _ _ _ _ _ _ _ qq1331 qq1334 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1336 := Cash.L.negD _ _ 1 qq1335 (Cash.L.packD _ _ qq1333)
                                        have qq1337 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq1338 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq550 rfl
                                        have qq1339 := Cash.Proof.mulL _ _ _ _ _ _ qq1337 qq1338 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1340 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
                                        have qq1341 := Cash.Proof.both _ _ _ _ _ _ _ qq174 qq1340 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1342 := Cash.L.negD _ _ _ qq1341 (Cash.L.posScaleD _ _ _ 2 qq1330 qq1339 qq1336)
                                        have qq1343 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
                                          ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1342
                                        have qq1344 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2735975327374928392891387008, 0, 89284⟩) (⟨0, 2735975327374928392891387008, 89284⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
                                        have qq1345 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨2735975327374928392891387008, 0, 89284⟩) (⟨789435607997403493120000000, 0, 17856⟩) qq550 rfl
                                        have qq1346 := Cash.Proof.mulL _ _ _ _ _ _ qq1344 qq1345 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1347 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
                                          ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps)
                                        have qq1348 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 191996160000000, 0⟩) (⟨789435607997403493120000000, 0, 17856⟩)
                                          (⟨789435604568928064000000000, 0, 17856⟩) rfl
                                        have qq1349 := @Cash.Proof.aj ℝ qq6 qq1322 (Cash.Proof.leaf ⟨789435604568928064000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let qq1350 := Cash.Proof.node qq1322 (Cash.Proof.leaf ⟨789435604568928064000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq1351 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1348 qq1349) (@Cash.Proof.aj ℝ qq6 qq1325 qq1350)
                                        have qq1352 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                          (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node qq1325 qq1350)
                                        have qq1353 := Cash.Proof.both _ _ _ _ _ _ _ qq1347 qq1351 qq1352
                                        have qq1354 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1329 (Cash.Proof.hmul _ _ _ _ _ qq1343 qq555 qq1346) qq1353
                                        have qq1355 := @Cash.Proof.aLeaf ℝ qq6 qq1096 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1356 := @Cash.Proof.cLeaf ℝ qq6 qq1096 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1357 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1023)
                                        have qq1358 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq19) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq17) qq523 qq1355 (Cash.Proof.left0 _ _ _ _ _ qq1356 qq1357)
                                        have qq1359 := @Cash.Proof.cLeaf ℝ qq6 qq1023 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1360 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1096) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1023) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1096) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq1023) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1356 qq1359 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1361 := Cash.L.negD _ _ 4 qq1360 (Cash.L.packD _ _ qq1358)
                                        have qq1362 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1096) rfl
                                        have qq1363 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1023) (@Eq.refl Bool true)
                                        let qq1364 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1023
                                        have qq1365 := Cash.Proof.mulL _ _ _ _ _ _ qq1362 qq1363 (@Cash.Proof.aj ℝ qq6 qq1097 qq1364)
                                        have qq1366 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1365 qq1361
                                        have qq1367 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1097 qq1364) Cash.Proof.Kind.eq qq1366
                                        have qq1368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1096) rfl
                                        have qq1369 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1023) rfl
                                        let qq1370 := Cash.Proof.leaf ⟨0, 4, 0⟩ qq1096
                                        have qq1371 := Cash.Proof.mulL _ _ _ _ _ _ qq1368 qq1369 (@Cash.Proof.aj ℝ qq6 qq1370 qq1027)
                                        have qq1372 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1354 (Cash.Proof.heqMul _ _ _ qq1367 qq1371) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq1325 qq1350 qq1370 qq1027 _ _ _
                                          (@Cash.Proof.aj ℝ _ qq1325 qq1370) (@Cash.Proof.aj ℝ _ qq1350 qq1027) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1373 := Real.log qq3
                                        let qq1374 := Cash.Proof.pre qq1373 1 Cash.Proof.eps
                                        have qq1375 := @Cash.Proof.cLeaf ℝ qq6 qq1374 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1376 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq1373) qq1375
                                        have qq1377 := @Cash.Proof.cLeaf ℝ qq6 qq13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1378 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq1377
                                        let qq1379 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq1374
                                        have qq1380 := Cash.Proof.normSub _ _ _ _ _ qq1376 qq1378 (@Cash.Proof.ajs ℝ qq6 qq1379 qq14)
                                        have qq1381 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq1380 (And.right (And.right (Cash.L.Rules.inv qq3)))
                                        have qq1382 := @Cash.Proof.cLeaf ℝ qq6 qq1374 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1383 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1374
                                        have qq1384 := @Cash.Proof.both ℝ _ qq14 qq1379 qq543 qq1383 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq540 qq1382 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1385 := Cash.L.negD _ _ 4 qq1384 (Cash.L.packD _ _ qq1381)
                                        have qq1386 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq543 qq1383) Cash.Proof.Kind.eq qq1385
                                        have qq1387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq13) rfl
                                        have qq1388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1374) (@Eq.refl Bool true)
                                        have qq1389 := @Cash.Proof.mulL ℝ _ qq543 qq1383 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) qq14 qq1379 (Cash.Proof.node qq14 qq1379) qq1387 qq1388 (@Cash.Proof.aj ℝ qq6 qq14 qq1379)
                                        let qq1391 := Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps
                                        let qq1392 := Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps
                                        let qq1393 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1392
                                        let qq1394 := Cash.Proof.node (Cash.Proof.node qq328 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1391)) qq1393
                                        have qq1395 := @Cash.Proof.cLeaf ℝ qq6 qq1392 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1396 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1391
                                        have qq1397 := Cash.Proof.left0 _ _ _ _ _ qq331 (@Cash.Proof.azl ℝ qq6 qq1396)
                                        have qq1398 := Cash.Proof.both _ _ _ _ _ _ _ qq1397 qq1395 (@Cash.Proof.azr ℝ qq6 qq1396)
                                        have qq1399 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq76) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq74) qq392 (@Cash.Proof.ajs ℝ qq6 qq1393 qq328) qq1398
                                        have qq1400 := @Cash.L.weaken ℝ _ qq74 1 3 rfl (Cash.L.refute _ _ qq354)
                                        have qq1401 := @Cash.Proof.cLeaf ℝ qq6 qq1392 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1402 := @Cash.Proof.cLeaf ℝ qq6 qq327 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1403 := @Cash.Proof.cLeaf ℝ qq6 qq1391 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1404 := Cash.Proof.both _ _ _ _ _ _ _ qq1402 qq1403 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1405 := Cash.Proof.both _ _ _ _ _ _ _ qq1404 qq1401 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1407 := fun (qq1390 : Cash.L.D qq1394 3) => Cash.L.orClash _ _ _ _ qq1399 qq1400 (Cash.L.negD _ _ _ qq1405 qq1390)
                                        have qq1408 := @Cash.L.unpackD ℝ qq6 qq1394 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1407)
                                        have qq1409 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12799744, 4⟩) (⟨0, 12799744, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1392) rfl
                                        have qq1410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12799744, 4⟩) (⟨0, 12799744, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        have qq1411 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 12799744, 4⟩) (⟨12799744, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1391) rfl
                                        have qq1412 := Cash.Proof.mulL _ _ _ _ _ _ qq1410 qq1411 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1413 := Cash.Proof.leaf ⟨12799744, 0, 4⟩ qq1391
                                        let qq1414 := Cash.Proof.leaf ⟨0, 12799744, 4⟩ qq1392
                                        have qq1415 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12799744, 4⟩ qq327) qq1413) qq1414
                                        have qq1416 := Cash.Proof.heqMul _ _ _ qq1408 (Cash.Proof.mulL _ _ _ _ _ _ qq1412 qq1409 qq1415)
                                        have qq1417 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1386 qq1389) qq1416 (@Cash.Proof.both ℝ _ qq14 qq1379 _ qq1414 _ _ _ (@Cash.Proof.right1 ℝ _ _ qq1413 qq14 _ _
                                          (@Cash.Proof.aj ℝ _ qq14 qq1413) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ qq1379 qq1414) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1418 := @Cash.Proof.aLeaf ℝ qq6 qq327 (⟨99998000, 0, 0⟩) (⟨0, 12799744, 4⟩) (⟨487190256, 0, 4⟩) rfl
                                        let qq1419 := Cash.Proof.leaf ⟨487190256, 0, 4⟩ qq327
                                        have qq1420 := Cash.Proof.left0 _ _ _ _ _ qq1418 (@Cash.Proof.aj ℝ qq6 qq1419 qq1318)
                                        let qq1421 := Cash.Proof.node qq1419 qq1318
                                        have qq1422 := @Cash.Proof.aj ℝ qq6 qq1421 (Cash.Proof.leaf ⟨789435604568928064000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let qq1423 := Cash.Proof.node qq1421 (Cash.Proof.leaf ⟨789435604568928064000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        have qq1424 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1420 qq1422) (@Cash.Proof.aj ℝ qq6 qq1423 qq1027)
                                        let qq1425 := Cash.Proof.node qq1423 qq1027
                                        let qq1426 := Cash.Proof.node qq14 qq1413
                                        have qq1427 := Cash.Proof.right0 _ _ _ _ _ qq1424 (@Cash.Proof.aj ℝ qq6 qq1425 qq1426)
                                        let qq1428 := Cash.Proof.node qq1325 qq1370
                                        let qq1429 := Cash.Proof.node qq1425 qq1426
                                        have qq1430 := Cash.Proof.left1 _ _ _ _ _ qq1427 (@Cash.Proof.aj ℝ qq6 qq1428 qq1429)
                                        let qq1431 := Cash.Proof.node qq1428 qq1429
                                        have qq1432 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                          (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1431
                                        have qq1433 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1431) (Cash.Proof.node qq1414 qq1379)
                                        have qq1434 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1430 qq1432) qq1433
                                        have qq1435 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1372 qq1417 qq1434
                                        let qq1436 := Cash.Proof.node qq1370 qq1284
                                        have qq1437 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1284 qq1370) (@Cash.Proof.aj ℝ qq6 qq1436 qq1217)
                                        let qq1438 := Cash.Proof.node qq1325 qq1238
                                        let qq1439 := Cash.Proof.node qq1436 qq1217
                                        have qq1440 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1238 qq1325) qq1437 (@Cash.Proof.aj ℝ qq6 qq1438 qq1439)
                                        let qq1441 := Cash.Proof.node qq1438 qq1439
                                        let qq1442 := Cash.Proof.node qq1291 qq1429
                                        have qq1443 := Cash.Proof.both _ _ _ _ _ _ _ qq1440 (@Cash.Proof.aj ℝ qq6 qq1291 qq1429) (@Cash.Proof.aj ℝ qq6 qq1441 qq1442)
                                        let qq1444 := Cash.Proof.node qq1441 qq1442
                                        have qq1445 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
                                          (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1444
                                        let qq1446 := Cash.Proof.node qq1220 qq1414
                                        let qq1447 := Cash.Proof.node qq1265 qq1379
                                        have qq1448 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1220 qq1414) (@Cash.Proof.aj ℝ qq6 qq1265 qq1379) (@Cash.Proof.aj ℝ qq6 qq1446 qq1447)
                                        have qq1449 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre
                                          (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) qq1444) (Cash.Proof.node qq1446 qq1447)
                                        have qq1450 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1443 qq1445) qq1448 qq1449
                                        have qq1451 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1294 qq1435 qq1450
                                        have qq1452 := @Cash.Proof.cLeaf ℝ qq6 qq325 (⟨99998000, 0, 0⟩) (⟨0, 99998000, 0⟩) rfl
                                        have qq1453 := @Cash.Proof.aLeaf ℝ qq6 qq229 (⟨999980000000, 0, 0⟩) (⟨0, 819183616000, 0⟩) (⟨180796384000, 0, 0⟩) rfl
                                        have qq1454 := Cash.Proof.both _ _ _ _ _ _ _ qq1452 qq1453 (@Cash.Proof.azl ℝ _ _)
                                        let qq1455 := Cash.Proof.leaf ⟨180796384000, 0, 0⟩ qq229
                                        have qq1456 := Cash.Proof.left1 _ _ _ _ _ qq1454 (@Cash.Proof.aj ℝ qq6 qq993 qq1455)
                                        let qq1457 := Cash.Proof.node qq993 qq1455
                                        have qq1458 := Cash.Proof.left0 _ _ _ _ _ qq1456 (@Cash.Proof.aj ℝ qq6 qq1457 qq1073)
                                        let qq1459 := Cash.Proof.node qq1457 qq1073
                                        have qq1460 := Cash.Proof.left1 _ _ _ _ _ qq1458 (@Cash.Proof.aj ℝ qq6 qq1082 qq1459)
                                        have qq1461 := @Cash.Proof.cLeaf ℝ qq6 qq1096 (⟨4, 0, 0⟩) (⟨0, 4, 0⟩) rfl
                                        have qq1462 := @Cash.Proof.cLeaf ℝ qq6 qq1108 (⟨399992000, 0, 0⟩) (⟨0, 399992000, 0⟩) rfl
                                        have qq1463 := @Cash.Proof.both ℝ _ qq1102 qq1124 qq1370 qq1284 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1461 qq1462 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1464 := @Cash.Proof.cLeaf ℝ qq6 qq1156 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                        have qq1465 := @Cash.Proof.left1 ℝ _ qq1170 qq1162 qq1217 Cash.Proof.z qq1170 qq1464 (@Cash.Proof.azr ℝ qq6 qq1170)
                                        have qq1466 := @Cash.Proof.both ℝ _ qq1173 qq1171 qq1436 qq1217 Cash.Proof.z qq1170 qq1170 qq1463 qq1465 (@Cash.Proof.azl ℝ qq6 qq1170)
                                        let qq1467 := Cash.Proof.node qq1082 qq1459
                                        have qq1468 := Cash.Proof.both _ _ _ _ _ _ _ qq1460 qq1466 (@Cash.Proof.aj ℝ qq6 qq1467 qq1170)
                                        have qq1469 := @Cash.Proof.cLeaf ℝ qq6 qq995 (⟨0, 199996000, 0⟩) (⟨199996000, 0, 0⟩) rfl
                                        have qq1470 := @Cash.Proof.right1 ℝ _ qq1289 qq1285 qq1003 Cash.Proof.z qq1289 qq1469 (@Cash.Proof.azr ℝ qq6 qq1289)
                                        have qq1471 := @Cash.Proof.right1 ℝ _ qq1423 qq1027 qq1026 Cash.Proof.z qq1423 qq1025 (@Cash.Proof.azr ℝ qq6 qq1423)
                                        let qq1472 := Cash.Proof.node qq1423 qq1426
                                        have qq1473 := @Cash.Proof.right0 ℝ _ qq1425 qq1426 qq1026 qq1423 qq1472 qq1471 (@Cash.Proof.aj ℝ qq6 qq1423 qq1426)
                                        have qq1474 := Cash.Proof.both _ _ _ _ _ _ _ qq1470 qq1473 (@Cash.Proof.aj ℝ qq6 qq1289 qq1472)
                                        have qq1475 := Cash.Proof.both _ _ _ _ _ _ _ qq1468 qq1474 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1476 := @Cash.Proof.ajs ℝ qq6 qq1181 (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
                                        let qq1477 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 31999360000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1181
                                        have qq1478 := Cash.Proof.left0 _ _ _ _ _ qq1476 (@Cash.Proof.aj ℝ qq6 qq1477 qq1182)
                                        let qq1479 := Cash.Proof.node qq1477 qq1182
                                        have qq1480 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) qq1479
                                        have qq1481 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) qq1479) (Cash.Proof.node (Cash.Proof.node qq1467 qq1170)
                                          (Cash.Proof.node qq1289 qq1472))
                                        have qq1482 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1478 qq1480) qq1475 qq1481
                                        let qq1483 := Cash.Proof.node qq1265 qq1089
                                        have qq1484 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1089 qq1265) (@Cash.Proof.aj ℝ qq6 qq1483 qq1163)
                                        let qq1485 := Cash.Proof.node qq1483 qq1163
                                        let qq1486 := Cash.Proof.node qq1103 qq1379
                                        have qq1487 := Cash.Proof.both _ _ _ _ _ _ _ qq1484 (@Cash.Proof.aj ℝ qq6 qq1103 qq1379) (@Cash.Proof.aj ℝ qq6 qq1485 qq1486)
                                        have qq1488 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1446 qq1190) (Cash.Proof.node qq1485 qq1486)
                                        have qq1489 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1190 qq1446) qq1487 qq1488
                                        have qq1490 := Cash.Proof.both _ _ _ _ _ _ _ qq1482 qq1489 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1492 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2735975327374928392891387008, 0, 89284⟩) (⟨0, 2735975327374928392891387008, 89284⟩) rfl
                                        have qq1493 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2735975327374928392891387008, 0, 89284⟩ Cash.Proof.eps) qq570 (Cash.Proof.leaf
                                          ⟨0, 2735975327374928392891387008, 89284⟩ Cash.Proof.eps) Cash.Proof.z qq570 qq1492 (@Cash.Proof.azl ℝ qq6 qq570)
                                        have qq1494 := Cash.Proof.left0 _ _ _ _ _ qq1493 (@Cash.Proof.aj ℝ qq6 qq570 qq584)
                                        have qq1495 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq570 qq584) qq598
                                        have qq1496 := @Cash.Proof.cLeaf ℝ qq6 qq657 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
                                        have qq1497 := @Cash.Proof.cLeaf ℝ qq6 qq711 (⟨204795904000, 0, 0⟩) (⟨0, 204795904000, 0⟩) rfl
                                        have qq1498 := @Cash.Proof.left1 ℝ _ qq694 qq717 qq992 Cash.Proof.z qq694 qq1497 (@Cash.Proof.azr ℝ qq6 qq694)
                                        have qq1499 := @Cash.Proof.both ℝ _ qq663 qq890 qq1142 qq992 Cash.Proof.z qq694 qq694 qq1496 qq1498 (@Cash.Proof.azl ℝ qq6 qq694)
                                        have qq1500 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨31999360000000, 0, 0⟩) (⟨0, 31999360000000, 0⟩) rfl
                                        have qq1501 := Cash.Proof.left1 _ _ _ _ _ qq1500 (@Cash.Proof.azr ℝ qq6 qq629)
                                        have qq1502 := Cash.Proof.both _ _ _ _ _ _ _ qq1501 qq1499 (@Cash.Proof.aj ℝ qq6 qq629 qq694)
                                        have qq1503 := @Cash.Proof.cLeaf ℝ qq6 qq775 (⟨6399872000, 0, 0⟩) (⟨0, 6399872000, 0⟩) rfl
                                        have qq1504 := @Cash.Proof.cLeaf ℝ qq6 qq801 (⟨7999840000000, 0, 0⟩) (⟨0, 7999840000000, 0⟩) rfl
                                        have qq1505 := @Cash.Proof.cLeaf ℝ qq6 qq831 (⟨799984000, 0, 0⟩) (⟨0, 799984000, 0⟩) rfl
                                        have qq1506 := @Cash.Proof.left0 ℝ _ qq837 qq850 qq1123 Cash.Proof.z qq850 qq1505 (@Cash.Proof.azl ℝ qq6 qq850)
                                        have qq1507 := @Cash.Proof.both ℝ _ qq807 qq856 qq1048 qq1123 Cash.Proof.z qq850 qq850 qq1504 qq1506 (@Cash.Proof.azl ℝ qq6 qq850)
                                        have qq1508 := @Cash.Proof.both ℝ _ qq781 qq868 qq1067 qq1179 Cash.Proof.z qq850 qq850 qq1503 qq1507 (@Cash.Proof.azl ℝ qq6 qq850)
                                        have qq1509 := Cash.Proof.both _ _ _ _ _ _ _ qq1502 qq1508 (@Cash.Proof.aj ℝ _ _ qq850)
                                        have qq1510 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1494 qq1495) qq1509 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1511 := @Cash.Proof.cLeaf ℝ qq6 qq561 (⟨0, 3199936000, 0⟩) (⟨3199936000, 0, 0⟩) rfl
                                        have qq1512 := @Cash.Proof.right1 ℝ _ qq1072 qq1068 qq571 Cash.Proof.z qq1072 qq1511 (@Cash.Proof.azr ℝ qq6 qq1072)
                                        have qq1513 := @Cash.Proof.aLeaf ℝ qq6 qq229 (⟨0, 51198976000, 0⟩) (⟨180796384000, 0, 0⟩) (⟨129597408000, 0, 0⟩) rfl
                                        let qq1514 := Cash.Proof.leaf ⟨129597408000, 0, 0⟩ qq229
                                        have qq1515 := Cash.Proof.right1 _ _ _ _ _ qq1513 (@Cash.Proof.aj ℝ qq6 qq993 qq1514)
                                        let qq1516 := Cash.Proof.node qq993 qq1514
                                        have qq1517 := Cash.Proof.both _ _ _ _ _ _ _ qq1515 qq1512 (@Cash.Proof.aj ℝ qq6 qq1516 qq1072)
                                        let qq1518 := Cash.Proof.node qq1516 qq1072
                                        have qq1519 := Cash.Proof.right1 _ _ _ _ _ qq1517 (@Cash.Proof.aj ℝ qq6 qq1082 qq1518)
                                        have qq1520 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1082 qq1518) qq1170
                                        have qq1521 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 789435604568928064000000000, 17856⟩)
                                          (⟨789435604568928064000000000, 0, 17856⟩) rfl
                                        have qq1522 := @Cash.Proof.aLeaf ℝ qq6 qq327 (⟨0, 435191296, 4⟩) (⟨487190256, 0, 4⟩) (⟨10399792, 0, 0⟩) rfl
                                        have qq1523 := @Cash.Proof.cLeaf ℝ qq6 qq184 (⟨0, 31999360000000, 0⟩) (⟨31999360000000, 0, 0⟩) rfl
                                        have qq1524 := Cash.Proof.both _ _ _ _ _ _ _ qq1522 qq1523 (@Cash.Proof.azr ℝ _ _)
                                        let qq1525 := Cash.Proof.leaf ⟨10399792, 0, 0⟩ qq327
                                        have qq1526 := Cash.Proof.both _ _ _ _ _ _ _ qq1524 qq1521 (@Cash.Proof.azr ℝ qq6 qq1525)
                                        have qq1527 := Cash.Proof.right0 _ _ _ _ _ qq1526 (@Cash.Proof.aj ℝ qq6 qq1525 qq1426)
                                        have qq1528 := @Cash.Proof.cLeaf ℝ qq6 qq708 (⟨0, 409591808000, 0⟩) (⟨409591808000, 0, 0⟩) rfl
                                        have qq1529 := @Cash.Proof.right0 ℝ _ qq1239 qq1264 qq718 Cash.Proof.z qq1264 qq1528 (@Cash.Proof.azl ℝ qq6 qq1264)
                                        have qq1530 := @Cash.Proof.right1 ℝ _ qq1218 (Cash.Proof.node qq1239 qq1264) qq718 qq1264 (Cash.Proof.node qq1218 qq1264) qq1529 (@Cash.Proof.aj ℝ qq6 qq1218 qq1264)
                                        have qq1531 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1218 qq1264) (Cash.Proof.node qq1525 qq1426)
                                        have qq1532 := Cash.Proof.both _ _ _ _ _ _ _ qq1530 qq1527 qq1531
                                        have qq1533 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1519 qq1520) qq1532 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1534 := Cash.Proof.both _ _ _ _ _ _ _ qq1510 qq1533 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1535 := Cash.Proof.node qq1187 qq793
                                        have qq1536 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq793 qq1187) (@Cash.Proof.aj ℝ qq6 qq1535 qq632)
                                        let qq1537 := Cash.Proof.node qq585 qq1020
                                        let qq1538 := Cash.Proof.node qq1535 qq632
                                        have qq1539 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq585 qq1020) qq1536 (@Cash.Proof.aj ℝ qq6 qq1537 qq1538)
                                        let qq1540 := Cash.Proof.node qq1537 qq1538
                                        have qq1541 := Cash.Proof.right1 _ _ _ _ _ qq1539 (@Cash.Proof.aj ℝ qq6 qq1446 qq1540)
                                        let qq1542 := Cash.Proof.node qq881 qq1163
                                        have qq1543 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq881 qq1163) (@Cash.Proof.aj ℝ qq6 qq1483 qq1542)
                                        let qq1544 := Cash.Proof.node qq1483 qq1542
                                        let qq1545 := Cash.Proof.node qq1486 qq860
                                        have qq1546 := Cash.Proof.both _ _ _ _ _ _ _ qq1543 (@Cash.Proof.ajs ℝ qq6 qq860 qq1486) (@Cash.Proof.aj ℝ qq6 qq1544 qq1545)
                                        have qq1547 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1446 qq1540) (Cash.Proof.node qq1544 qq1545)
                                        have qq1548 := Cash.Proof.both _ _ _ _ _ _ _ qq1541 qq1546 qq1547
                                        have qq1549 := Cash.Proof.both _ _ _ _ _ _ _ qq1534 qq1548 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1551 := @Cash.Proof.aLeaf ℝ qq6 qq1374 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1552 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normAtom ℝ qq6 qq1373)
                                        have qq1553 := @Cash.Proof.cLeaf ℝ qq6 qq1374 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1554 := @Cash.Proof.left1 ℝ _ qq1257 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1374) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1374) Cash.Proof.z qq1257 qq1553 (@Cash.Proof.azr ℝ qq6 qq1257)
                                        have qq1555 := Cash.L.sqLinked _ _ _ _ _ _ qq1552 qq1242 qq946 qq1551 qq1554
                                        have qq1556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 4⟩) (⟨0, 2, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1245) rfl
                                        have qq1557 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 2, 4⟩) (⟨4, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1374) rfl
                                        let qq1558 := Cash.Proof.leaf ⟨0, 2, 4⟩ qq1245
                                        let qq1559 := Cash.Proof.leaf ⟨4, 0, 4⟩ qq1374
                                        have qq1560 := Cash.Proof.mulL _ _ _ _ _ _ qq1556 qq1557 (@Cash.Proof.aj ℝ qq6 qq1558 qq1559)
                                        have qq1561 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1555)) qq1560
                                        let qq1563 := Cash.Proof.pre (Cash.L.Lg qq33) 1 Cash.Proof.eps
                                        let qq1564 := Cash.Proof.pre (Cash.L.Lg qq35) 1 Cash.Proof.eps
                                        let qq1565 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1564
                                        let qq1566 := Cash.Proof.node (Cash.Proof.node qq1198 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1563)) qq1565
                                        have qq1567 := @Cash.Proof.cLeaf ℝ qq6 qq1564 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1568 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1563
                                        have qq1569 := Cash.Proof.left0 _ _ _ _ _ qq444 (@Cash.Proof.azl ℝ qq6 qq1568)
                                        have qq1570 := Cash.Proof.both _ _ _ _ _ _ _ qq1569 qq1567 (@Cash.Proof.azr ℝ qq6 qq1568)
                                        have qq1571 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq35) qq440 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq33) qq502
                                          (@Cash.Proof.ajs ℝ qq6 qq1565 qq1198) qq1570
                                        have qq1572 := @Cash.L.weaken ℝ _ qq33 1 3 rfl (Cash.L.refute _ _ qq464)
                                        have qq1573 := @Cash.Proof.cLeaf ℝ qq6 qq1564 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1574 := @Cash.Proof.cLeaf ℝ qq6 qq1563 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1575 := Cash.Proof.both _ _ _ _ _ _ _ qq1206 qq1574 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1576 := Cash.Proof.both _ _ _ _ _ _ _ qq1575 qq1573 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1578 := fun (qq1562 : Cash.L.D qq1566 3) => Cash.L.orClash _ _ _ _ qq1571 qq1572 (Cash.L.negD _ _ _ qq1576 qq1562)
                                        have qq1579 := @Cash.L.unpackD ℝ qq6 qq1566 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1578)
                                        have qq1580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1564) rfl
                                        have qq1581 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq1582 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1563) rfl
                                        have qq1583 := Cash.Proof.mulL _ _ _ _ _ _ qq1581 qq1582 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1584 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq443) (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1563)
                                        let qq1585 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1564
                                        have qq1586 := Cash.Proof.mulL _ _ _ _ _ _ qq1583 qq1580 (@Cash.Proof.aj ℝ qq6 qq1584 qq1585)
                                        have qq1587 := Cash.Proof.hadd _ _ _ _ _ qq1561 (Cash.Proof.heqMul _ _ _ qq1579 qq1586) (@Cash.Proof.left1 ℝ _ qq1558 qq1559 _ _ _ (@Cash.Proof.ajs ℝ _ qq1559 _) (@Cash.Proof.aj ℝ _ qq1558 _))
                                        let qq1589 := Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps
                                        let qq1590 := Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps
                                        let qq1591 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1590
                                        let qq1592 := Cash.Proof.node qq328 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1589) qq1591)
                                        have qq1593 := @Cash.Proof.cLeaf ℝ qq6 qq1590 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1594 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1589
                                        have qq1595 := Cash.Proof.left1 _ _ _ _ _ qq1593 (@Cash.Proof.azr ℝ qq6 qq1594)
                                        have qq1596 := Cash.Proof.both _ _ _ _ _ _ _ qq331 qq1595 (@Cash.Proof.azl ℝ qq6 qq1594)
                                        have qq1597 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq66) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq64) qq405 (@Cash.Proof.ajs ℝ qq6 qq1591 qq328) qq1596
                                        have qq1598 := @Cash.L.weaken ℝ _ qq64 1 3 rfl (Cash.L.refute _ _ qq364)
                                        have qq1599 := @Cash.Proof.cLeaf ℝ qq6 qq1589 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1600 := @Cash.Proof.cLeaf ℝ qq6 qq1590 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1601 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1589) qq1591 qq1594 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1590) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1599 qq1600
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1602 := Cash.Proof.both _ _ _ _ _ _ _ qq1402 qq1601 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1604 := fun (qq1588 : Cash.L.D qq1592 3) => Cash.L.orClash _ _ _ _ qq1597 qq1598 (Cash.L.negD _ _ _ qq1602 qq1588)
                                        have qq1605 := @Cash.L.unpackD ℝ qq6 qq1592 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1604)
                                        have qq1606 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 799984, 4⟩) (⟨0, 799984, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        have qq1607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 799984, 4⟩) (⟨799984, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1589) rfl
                                        have qq1608 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 799984, 4⟩) (⟨0, 799984, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1590) (@Eq.refl Bool true)
                                        let qq1609 := Cash.Proof.leaf ⟨799984, 0, 4⟩ qq1589
                                        let qq1610 := Cash.Proof.leaf ⟨0, 799984, 4⟩ qq1590
                                        have qq1611 := Cash.Proof.mulL _ _ _ _ _ _ qq1607 qq1608 (@Cash.Proof.aj ℝ qq6 qq1609 qq1610)
                                        let qq1612 := Cash.Proof.leaf ⟨0, 799984, 4⟩ qq327
                                        have qq1613 := @Cash.Proof.aj ℝ qq6 qq1612 (Cash.Proof.node qq1609 qq1610)
                                        have qq1614 := Cash.Proof.heqMul _ _ _ qq1605 (Cash.Proof.mulL _ _ _ _ _ _ qq1606 qq1611 qq1613)
                                        have qq1615 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq137
                                        have qq1616 := @Cash.Proof.aLeaf ℝ qq6 qq1033 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1617 := @Cash.Proof.cLeaf ℝ qq6 qq1033 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1618 := Cash.Proof.pre (Cash.L.Lg qq137) 1 Cash.Proof.eps
                                        let qq1619 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1618
                                        have qq1620 := Cash.Proof.left0 _ _ _ _ _ qq1617 (@Cash.Proof.azl ℝ qq6 qq1619)
                                        have qq1621 := Cash.L.sqLinked _ _ _ _ _ _ qq1030 qq1615 qq211 qq1616 qq1620
                                        have qq1622 := @Cash.Proof.cLeaf ℝ qq6 qq1618 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1623 := Cash.Proof.both _ _ _ _ _ _ _ qq1617 qq1622 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1624 := Cash.L.negD _ _ 4 qq1623 (Cash.L.packD _ _ qq1621)
                                        have qq1625 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1033) rfl
                                        have qq1626 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1618) rfl
                                        have qq1627 := Cash.Proof.mulL _ _ _ _ _ _ qq1625 qq1626 (@Cash.Proof.aj ℝ _ qq1034 _)
                                        have qq1628 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1627 qq1624
                                        have qq1629 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1034 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1618)) Cash.Proof.Kind.eq qq1628
                                        have qq1630 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3999920000000, 0⟩) (⟨0, 3999920000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1033) rfl
                                        have qq1631 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3999920000000, 0⟩) (⟨1999960000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1618) rfl
                                        have qq1632 := Cash.Proof.mulL _ _ _ _ _ _ qq1630 qq1631 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1633 := Cash.Proof.hadd _ _ _ _ _ qq1614 (Cash.Proof.heqMul _ _ _ qq1629 qq1632) (@Cash.Proof.both ℝ _ qq1612 _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq1612 _)
                                          (@Cash.Proof.left0 ℝ _ qq1609 qq1610 _ _ _ (@Cash.Proof.aj ℝ _ qq1609 _) (@Cash.Proof.aj ℝ _ _ qq1610)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1634 := Cash.Proof.leaf ⟨0, 3999920000000, 0⟩ qq1033
                                        let qq1635 := Cash.Proof.node qq1558 qq1612
                                        have qq1636 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1558 qq1612) (@Cash.Proof.aj ℝ qq6 qq1634 qq1635)
                                        let qq1637 := Cash.Proof.node qq1609 (Cash.Proof.leaf ⟨1999960000000, 0, 0⟩ qq1618)
                                        let qq1638 := Cash.Proof.node qq1584 qq1637
                                        have qq1639 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1584 qq1637) (@Cash.Proof.aj ℝ qq6 qq1638 qq1585)
                                        let qq1640 := Cash.Proof.node qq1638 qq1585
                                        let qq1641 := Cash.Proof.node qq1610 qq1559
                                        have qq1642 := Cash.Proof.both _ _ _ _ _ _ _ qq1639 (@Cash.Proof.ajs ℝ qq6 qq1559 qq1610) (@Cash.Proof.aj ℝ qq6 qq1640 qq1641)
                                        have qq1643 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1634 qq1635) (Cash.Proof.node qq1640 qq1641)
                                        have qq1644 := Cash.Proof.both _ _ _ _ _ _ _ qq1636 qq1642 qq1643
                                        have qq1645 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1587 qq1633 qq1644
                                        have qq1646 := @Cash.Proof.aLeaf ℝ qq6 qq1197 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1647 := @Cash.Proof.cLeaf ℝ qq6 qq1197 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1648 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1197) qq1565 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1197) Cash.Proof.z qq1565 qq1647 (@Cash.Proof.azl ℝ qq6 qq1565)
                                        have qq1649 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq37) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq35) qq500 qq1646 qq1648
                                        have qq1650 := Cash.Proof.both _ _ _ _ _ _ _ qq1647 qq1573 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1651 := Cash.L.negD _ _ 4 qq1650 (Cash.L.packD _ _ qq1649)
                                        have qq1652 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1197) rfl
                                        have qq1653 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1564) rfl
                                        have qq1654 := Cash.Proof.mulL _ _ _ _ _ _ qq1652 qq1653 (@Cash.Proof.aj ℝ _ qq1201 _)
                                        have qq1655 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1654 qq1651
                                        have qq1656 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1201 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1564)) Cash.Proof.Kind.eq qq1655
                                        have qq1657 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1197) rfl
                                        have qq1658 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1564) rfl
                                        have qq1659 := Cash.Proof.mulL _ _ _ _ _ _ qq1657 qq1658 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1660 := @Cash.Proof.aLeaf ℝ qq6 qq679 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1661 := @Cash.Proof.cLeaf ℝ qq6 qq679 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1662 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq679) qq1393 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq679) Cash.Proof.z qq1393 qq1661 (@Cash.Proof.azl ℝ qq6 qq1393)
                                        have qq1663 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq78) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq76) qq390 qq1660 qq1662
                                        have qq1664 := Cash.Proof.both _ _ _ _ _ _ _ qq1661 qq1401 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1665 := Cash.L.negD _ _ 4 qq1664 (Cash.L.packD _ _ qq1663)
                                        have qq1666 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq679) rfl
                                        have qq1667 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1392) rfl
                                        let qq1668 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1392
                                        have qq1669 := Cash.Proof.mulL _ _ _ _ _ _ qq1666 qq1667 (@Cash.Proof.aj ℝ qq6 qq680 qq1668)
                                        have qq1670 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1669 qq1665
                                        have qq1671 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq680 qq1668) Cash.Proof.Kind.eq qq1670
                                        have qq1672 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599488, 4⟩) (⟨0, 25599488, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq679) rfl
                                        have qq1673 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25599488, 4⟩) (⟨12799744, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1392) rfl
                                        let qq1674 := Cash.Proof.leaf ⟨0, 25599488, 4⟩ qq679
                                        let qq1675 := Cash.Proof.leaf ⟨12799744, 0, 4⟩ qq1392
                                        have qq1676 := Cash.Proof.mulL _ _ _ _ _ _ qq1672 qq1673 (@Cash.Proof.aj ℝ qq6 qq1674 qq1675)
                                        have qq1677 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1656 qq1659) (Cash.Proof.heqMul _ _ _ qq1671 qq1676) (@Cash.Proof.both ℝ _ _ _ qq1674 qq1675 _ _ _ (@Cash.Proof.ajs ℝ _ _ qq1674)
                                          (@Cash.Proof.aj ℝ _ _ qq1675) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1678 := Cash.Proof.leaf ⟨0, 512, 0⟩ qq1197
                                        let qq1679 := Cash.Proof.node qq1678 qq1558
                                        have qq1680 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1558 qq1678) (@Cash.Proof.aj ℝ qq6 qq1679 qq1612)
                                        let qq1681 := Cash.Proof.node qq1679 qq1612
                                        have qq1682 := Cash.Proof.left1 _ _ _ _ _ qq1680 (@Cash.Proof.aj ℝ qq6 qq1634 qq1681)
                                        have qq1683 := @Cash.Proof.aj ℝ qq6 qq1674 (Cash.Proof.node qq1634 qq1681)
                                        have qq1684 := @Cash.Proof.cLeaf ℝ qq6 qq1564 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
                                        have qq1685 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1564) qq1675 qq1585 Cash.Proof.z qq1675 qq1684 (@Cash.Proof.azl ℝ qq6 qq1675)
                                        have qq1686 := Cash.Proof.left1 _ _ _ _ _ qq1685 (@Cash.Proof.aj ℝ qq6 qq1638 qq1675)
                                        have qq1687 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1638 qq1675) qq1641
                                        have qq1688 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1682 qq1683) (Cash.Proof.left0 _ _ _ _ _ qq1686 qq1687) (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1689 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1645 qq1677 qq1688
                                        let qq1690 := Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps
                                        have qq1691 := @Cash.Proof.aLeaf ℝ qq6 qq1690 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1692 := @Cash.Proof.cLeaf ℝ qq6 qq1690 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1693 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq575)
                                        have qq1694 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq62) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq60) qq410 qq1691 (Cash.Proof.left1 _ _ _ _ _ qq1692 qq1693)
                                        have qq1695 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨199996, 0, 4⟩) (⟨199996, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq575) rfl
                                        have qq1696 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨199996, 0, 4⟩) (⟨0, 399992, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1690) (@Eq.refl Bool true)
                                        let qq1697 := Cash.Proof.leaf ⟨199996, 0, 4⟩ qq575
                                        let qq1698 := Cash.Proof.leaf ⟨0, 399992, 4⟩ qq1690
                                        have qq1699 := Cash.Proof.mulL _ _ _ _ _ _ qq1695 qq1696 (@Cash.Proof.aj ℝ qq6 qq1697 qq1698)
                                        have qq1700 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1694)) qq1699
                                        have qq1701 := @Cash.Proof.aLeaf ℝ qq6 qq1618 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1702 := @Cash.Proof.cLeaf ℝ qq6 qq1618 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1703 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq227)
                                        have qq1704 := Cash.L.sqLinked _ _ _ _ _ _ qq1615 qq225 qq214 qq1701 (Cash.Proof.left0 _ _ _ _ _ qq1702 qq1703)
                                        have qq1705 := @Cash.Proof.cLeaf ℝ qq6 qq227 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1706 := Cash.Proof.both _ _ _ _ _ _ _ qq1702 qq1705 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1707 := Cash.L.negD _ _ 4 qq1706 (Cash.L.packD _ _ qq1704)
                                        have qq1708 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1618) rfl
                                        have qq1709 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq227) rfl
                                        have qq1710 := Cash.Proof.mulL _ _ _ _ _ _ qq1708 qq1709 (@Cash.Proof.aj ℝ _ qq1619 _)
                                        have qq1711 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1710 qq1707
                                        have qq1712 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1619 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq227)) Cash.Proof.Kind.eq qq1711
                                        have qq1713 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1999960000000, 0⟩) (⟨0, 1999960000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1618) rfl
                                        have qq1714 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1999960000000, 0⟩) (⟨999980000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq227) rfl
                                        have qq1715 := Cash.Proof.mulL _ _ _ _ _ _ qq1713 qq1714 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1716 := Cash.Proof.hadd _ _ _ _ _ qq1700 (Cash.Proof.heqMul _ _ _ qq1712 qq1715) (@Cash.Proof.left0 ℝ _ qq1697 qq1698 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ qq1697 _ _ (@Cash.Proof.aj ℝ _ qq1697 _)
                                          (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ qq1698))
                                        let qq1718 := Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps
                                        let qq1719 := Cash.Proof.pre (Cash.L.Lg qq115) 1 Cash.Proof.eps
                                        let qq1720 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1719
                                        let qq1721 := Cash.Proof.node qq230 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1718) qq1720)
                                        have qq1722 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq115
                                        have qq1723 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq113
                                        have qq1724 := @Cash.Proof.cLeaf ℝ qq6 qq1719 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1725 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1718
                                        have qq1726 := Cash.Proof.left1 _ _ _ _ _ qq1724 (@Cash.Proof.azr ℝ qq6 qq1725)
                                        have qq1727 := Cash.Proof.both _ _ _ _ _ _ _ qq619 qq1726 (@Cash.Proof.azl ℝ qq6 qq1725)
                                        have qq1728 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1722 qq131 qq1723 qq288 (@Cash.Proof.ajs ℝ qq6 qq1720 qq230) qq1727
                                        have qq1729 := @Cash.L.weaken ℝ _ qq113 1 3 rfl (Cash.L.refute _ _ qq250)
                                        have qq1730 := @Cash.Proof.cLeaf ℝ qq6 qq229 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1731 := @Cash.Proof.cLeaf ℝ qq6 qq1718 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1732 := @Cash.Proof.cLeaf ℝ qq6 qq1719 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1733 := Cash.Proof.both _ _ _ _ _ _ _ qq1731 qq1732 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1734 := Cash.Proof.both _ _ _ _ _ _ _ qq1730 qq1733 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1736 := fun (qq1717 : Cash.L.D qq1721 3) => Cash.L.orClash _ _ _ _ qq1728 qq1729 (Cash.L.negD _ _ _ qq1734 qq1717)
                                        have qq1737 := @Cash.L.unpackD ℝ qq6 qq1721 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1736)
                                        have qq1738 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599488000, 0⟩) (⟨0, 25599488000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        have qq1739 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25599488000, 0⟩) (⟨25599488000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1718) rfl
                                        have qq1740 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599488000, 0⟩) (⟨0, 25599488000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1719) rfl
                                        have qq1741 := Cash.Proof.mulL _ _ _ _ _ _ qq1739 qq1740 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1742 := Cash.Proof.leaf ⟨0, 25599488000, 0⟩ qq229
                                        let qq1743 := Cash.Proof.leaf ⟨25599488000, 0, 0⟩ qq1718
                                        let qq1744 := Cash.Proof.leaf ⟨0, 25599488000, 0⟩ qq1719
                                        have qq1745 := @Cash.Proof.aj ℝ qq6 qq1742 (Cash.Proof.node qq1743 qq1744)
                                        have qq1746 := Cash.Proof.heqMul _ _ _ qq1737 (Cash.Proof.mulL _ _ _ _ _ _ qq1738 qq1741 qq1745)
                                        let qq1747 := Cash.Proof.node qq1697 (Cash.Proof.leaf ⟨999980000000, 0, 0⟩ qq227)
                                        let qq1748 := Cash.Proof.leaf ⟨0, 1999960000000, 0⟩ qq1618
                                        let qq1749 := Cash.Proof.node qq1747 qq1743
                                        have qq1750 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1747 qq1743) (@Cash.Proof.aj ℝ qq6 qq1748 qq1749)
                                        let qq1751 := Cash.Proof.node qq1748 qq1749
                                        let qq1752 := Cash.Proof.node qq1744 qq1698
                                        have qq1753 := Cash.Proof.both _ _ _ _ _ _ _ qq1750 (@Cash.Proof.ajs ℝ qq6 qq1698 qq1744) (@Cash.Proof.aj ℝ qq6 qq1751 qq1752)
                                        have qq1754 := @Cash.Proof.aj ℝ qq6 qq1742 (Cash.Proof.node qq1751 qq1752)
                                        have qq1755 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1716 qq1746 (Cash.Proof.right1 _ _ _ _ _ qq1753 qq1754)
                                        have qq1756 := @Cash.Proof.aLeaf ℝ qq6 qq578 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1757 := @Cash.Proof.cLeaf ℝ qq6 qq578 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1758 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq429)
                                        have qq1759 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq58) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq56) qq415 qq1756 (Cash.Proof.left0 _ _ _ _ _ qq1757 qq1758)
                                        have qq1760 := @Cash.Proof.cLeaf ℝ qq6 qq429 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1761 := Cash.Proof.both _ _ _ _ _ _ _ qq1757 qq1760 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1762 := Cash.L.negD _ _ 4 qq1761 (Cash.L.packD _ _ qq1759)
                                        have qq1763 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq578) rfl
                                        have qq1764 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq429) rfl
                                        let qq1765 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq429
                                        have qq1766 := Cash.Proof.mulL _ _ _ _ _ _ qq1763 qq1764 (@Cash.Proof.aj ℝ qq6 qq579 qq1765)
                                        have qq1767 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1766 qq1762
                                        have qq1768 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq579 qq1765) Cash.Proof.Kind.eq qq1767
                                        have qq1769 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 99998, 4⟩) (⟨0, 99998, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq578) rfl
                                        have qq1770 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 99998, 4⟩) (⟨49999, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq429) rfl
                                        let qq1771 := Cash.Proof.leaf ⟨0, 99998, 4⟩ qq578
                                        let qq1772 := Cash.Proof.leaf ⟨49999, 0, 4⟩ qq429
                                        have qq1773 := Cash.Proof.mulL _ _ _ _ _ _ qq1769 qq1770 (@Cash.Proof.aj ℝ qq6 qq1771 qq1772)
                                        let qq1775 := Cash.Proof.node (Cash.Proof.node qq593 qq328) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq785)
                                        have qq1776 := @Cash.Proof.cLeaf ℝ qq6 qq592 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1777 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq592) qq334 qq593 qq328 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1776 qq331 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1778 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq785)
                                        have qq1779 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91)
                                          (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq82) qq382 (@Cash.Proof.aj ℝ qq6 qq593 qq328) (Cash.Proof.left0 _ _ _ _ _ qq1777 qq1778)
                                        have qq1780 := @Cash.L.weaken ℝ _ qq82 1 3 rfl (Cash.L.refute _ _ qq346)
                                        have qq1781 := @Cash.Proof.cLeaf ℝ qq6 qq785 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1782 := @Cash.Proof.cLeaf ℝ qq6 qq592 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1783 := @Cash.Proof.both ℝ _ qq593 qq328 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq592) qq334 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1782 qq1402 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1784 := Cash.Proof.both _ _ _ _ _ _ _ qq1783 qq1781 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1786 := fun (qq1774 : Cash.L.D qq1775 3) => Cash.L.orClash _ _ _ _ qq1779 qq1780 (Cash.L.negD _ _ _ qq1784 qq1774)
                                        have qq1787 := @Cash.L.unpackD ℝ qq6 qq1775 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1786)
                                        have qq1788 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51198976, 4⟩) (⟨51198976, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq785) rfl
                                        have qq1789 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51198976, 4⟩) (⟨0, 51198976, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq592) rfl
                                        have qq1790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51198976, 4⟩) (⟨0, 51198976, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq327) rfl
                                        let qq1791 := Cash.Proof.leaf ⟨0, 51198976, 4⟩ qq592
                                        let qq1792 := Cash.Proof.leaf ⟨0, 51198976, 4⟩ qq327
                                        have qq1793 := Cash.Proof.mulL _ _ _ _ _ _ qq1789 qq1790 (@Cash.Proof.aj ℝ qq6 qq1791 qq1792)
                                        let qq1794 := Cash.Proof.leaf ⟨51198976, 0, 4⟩ qq785
                                        have qq1795 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1791 qq1792) qq1794
                                        have qq1796 := Cash.Proof.heqMul _ _ _ qq1787 (Cash.Proof.mulL _ _ _ _ _ _ qq1793 qq1788 qq1795)
                                        have qq1797 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1768 qq1773) qq1796 (@Cash.Proof.both ℝ _ qq1771 qq1772 _ qq1794 _ _ _ (@Cash.Proof.right0 ℝ _ qq1791 qq1792 qq1771 _ _
                                          (@Cash.Proof.aj ℝ _ qq1771 qq1791) (@Cash.Proof.aj ℝ _ _ qq1792)) (@Cash.Proof.aj ℝ _ qq1772 qq1794) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1798 := Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps
                                        have qq1799 := @Cash.Proof.aLeaf ℝ qq6 qq1798 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1800 := @Cash.Proof.cLeaf ℝ qq6 qq1798 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1801 := Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps
                                        let qq1802 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1801
                                        have qq1803 := Cash.Proof.left1 _ _ _ _ _ qq1800 (@Cash.Proof.azr ℝ qq6 qq1802)
                                        have qq1804 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq72) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq70) qq397 qq1799 qq1803
                                        have qq1805 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199936, 0, 4⟩) (⟨3199936, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1801) (@Eq.refl Bool true)
                                        have qq1806 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3199936, 0, 4⟩) (⟨0, 6399872, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1798) (@Eq.refl Bool true)
                                        let qq1807 := Cash.Proof.leaf ⟨3199936, 0, 4⟩ qq1801
                                        let qq1808 := Cash.Proof.leaf ⟨0, 6399872, 4⟩ qq1798
                                        have qq1809 := Cash.Proof.mulL _ _ _ _ _ _ qq1805 qq1806 (@Cash.Proof.aj ℝ qq6 qq1807 qq1808)
                                        have qq1810 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1804)) qq1809
                                        have qq1811 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1797 qq1810 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ qq1807 qq1808 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1807)
                                          (@Cash.Proof.aj ℝ _ _ qq1808)) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq1812 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq121
                                        let qq1813 := Cash.Proof.pre (Cash.L.Lg qq121) 1 Cash.Proof.eps
                                        have qq1814 := @Cash.Proof.aLeaf ℝ qq6 qq1813 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1815 := @Cash.Proof.cLeaf ℝ qq6 qq1813 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1816 := @Cash.Proof.left1 ℝ _ qq617 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1813) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1813) Cash.Proof.z qq617 qq1815 (@Cash.Proof.azr ℝ qq6 qq617)
                                        have qq1817 := Cash.L.sqLinked _ _ _ _ _ _ qq1812 qq615 qq281 qq1814 qq1816
                                        have qq1818 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51198976000, 0, 0⟩) (⟨51198976000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq613) rfl
                                        have qq1819 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51198976000, 0, 0⟩) (⟨0, 102397952000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1813) (@Eq.refl Bool true)
                                        let qq1820 := Cash.Proof.leaf ⟨51198976000, 0, 0⟩ qq613
                                        let qq1821 := Cash.Proof.leaf ⟨0, 102397952000, 0⟩ qq1813
                                        have qq1822 := Cash.Proof.mulL _ _ _ _ _ _ qq1818 qq1819 (@Cash.Proof.aj ℝ qq6 qq1820 qq1821)
                                        have qq1823 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1817)) qq1822
                                        have qq1824 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1811 qq1823 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ qq1808 qq1820 qq1821 _ _ _ (@Cash.Proof.aj ℝ _ _ qq1820)
                                          (@Cash.Proof.ajs ℝ _ qq1808 qq1821) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1825 := Cash.Proof.node qq1772 qq1794
                                        let qq1826 := Cash.Proof.node (Cash.Proof.node qq1825 qq1807) qq1820
                                        let qq1827 := Cash.Proof.node qq1749 qq1826
                                        have qq1828 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1749 qq1826) (@Cash.Proof.aj ℝ qq6 qq1748 qq1827)
                                        let qq1829 := Cash.Proof.node qq1744 qq1821
                                        have qq1830 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1744 qq1821) (@Cash.Proof.aj ℝ qq6 qq1829 qq1808)
                                        let qq1831 := Cash.Proof.node qq1829 qq1808
                                        have qq1832 := Cash.Proof.left0 _ _ _ _ _ qq1830 (@Cash.Proof.aj ℝ qq6 qq1831 qq1698)
                                        let qq1833 := Cash.Proof.node qq1748 qq1827
                                        let qq1834 := Cash.Proof.node qq1831 qq1698
                                        have qq1835 := Cash.Proof.both _ _ _ _ _ _ _ qq1828 qq1832 (@Cash.Proof.aj ℝ qq6 qq1833 qq1834)
                                        let qq1836 := Cash.Proof.node qq1771 qq1791
                                        let qq1837 := Cash.Proof.node qq1742 qq1792
                                        have qq1838 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1742 qq1792) (@Cash.Proof.aj ℝ qq6 qq1836 qq1837)
                                        have qq1839 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1836 qq1837) (Cash.Proof.node qq1833 qq1834)
                                        have qq1840 := Cash.Proof.both _ _ _ _ _ _ _ qq1838 qq1835 qq1839
                                        have qq1841 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1755 qq1824 qq1840
                                        have qq1842 := @Cash.Proof.aLeaf ℝ qq6 qq327 (⟨0, 799984, 4⟩) (⟨0, 51198976, 4⟩) (⟨0, 10399792, 0⟩) rfl
                                        let qq1843 := Cash.Proof.leaf ⟨0, 10399792, 0⟩ qq327
                                        have qq1844 := Cash.Proof.left1 _ _ _ _ _ qq1842 (@Cash.Proof.aj ℝ qq6 qq1679 qq1843)
                                        let qq1845 := Cash.Proof.node qq1742 qq1634
                                        let qq1846 := Cash.Proof.node qq1679 qq1843
                                        have qq1847 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1634 qq1742) qq1844 (@Cash.Proof.aj ℝ qq6 qq1845 qq1846)
                                        have qq1848 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1836 qq1674) (Cash.Proof.node qq1845 qq1846)
                                        have qq1849 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1674 qq1836) qq1847 qq1848
                                        have qq1850 := @Cash.Proof.cLeaf ℝ qq6 qq1618 (⟨1999960000000, 0, 0⟩) (⟨0, 1999960000000, 0⟩) rfl
                                        have qq1851 := @Cash.Proof.left1 ℝ _ qq1609 (Cash.Proof.leaf ⟨1999960000000, 0, 0⟩ qq1618) qq1748 Cash.Proof.z qq1609 qq1850 (@Cash.Proof.azr ℝ qq6 qq1609)
                                        have qq1852 := Cash.Proof.left1 _ _ _ _ _ qq1851 (@Cash.Proof.aj ℝ qq6 qq1584 qq1609)
                                        let qq1853 := Cash.Proof.node qq1584 qq1609
                                        have qq1854 := Cash.Proof.left0 _ _ _ _ _ qq1852 (@Cash.Proof.aj ℝ qq6 qq1853 qq1675)
                                        let qq1855 := Cash.Proof.node qq1853 qq1675
                                        have qq1856 := Cash.Proof.right0 _ _ _ _ _ qq1854 (@Cash.Proof.aj ℝ qq6 qq1855 qq1827)
                                        let qq1857 := Cash.Proof.node qq1610 qq1808
                                        have qq1858 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1610 qq1808) (@Cash.Proof.aj ℝ qq6 qq1829 qq1857)
                                        let qq1859 := Cash.Proof.node qq1829 qq1857
                                        let qq1860 := Cash.Proof.node qq1698 qq1559
                                        have qq1861 := Cash.Proof.both _ _ _ _ _ _ _ qq1858 (@Cash.Proof.ajs ℝ qq6 qq1559 qq1698) (@Cash.Proof.aj ℝ qq6 qq1859 qq1860)
                                        have qq1862 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1855 qq1827) (Cash.Proof.node qq1859 qq1860)
                                        have qq1863 := Cash.Proof.both _ _ _ _ _ _ _ qq1856 qq1861 qq1862
                                        have qq1864 := Cash.Proof.both _ _ _ _ _ _ _ qq1849 qq1863 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1865 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1689 qq1841 qq1864
                                        have qq1866 := @Cash.Proof.aLeaf ℝ qq6 qq611 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1867 := @Cash.Proof.cLeaf ℝ qq6 qq611 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1868 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq611) qq1720 (Cash.Proof.leaf ⟨2, 0, 0⟩ qq611) Cash.Proof.z qq1720 qq1867 (@Cash.Proof.azl ℝ qq6 qq1720)
                                        have qq1869 := Cash.L.sqLinked _ _ _ _ _ _ qq616 qq1722 qq286 qq1866 qq1868
                                        have qq1870 := Cash.Proof.both _ _ _ _ _ _ _ qq1867 qq1732 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1871 := Cash.L.negD _ _ 4 qq1870 (Cash.L.packD _ _ qq1869)
                                        have qq1872 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq611) rfl
                                        have qq1873 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1719) rfl
                                        let qq1874 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1719
                                        have qq1875 := Cash.Proof.mulL _ _ _ _ _ _ qq1872 qq1873 (@Cash.Proof.aj ℝ qq6 qq612 qq1874)
                                        have qq1876 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1875 qq1871
                                        have qq1877 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq612 qq1874) Cash.Proof.Kind.eq qq1876
                                        have qq1878 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51198976000, 0⟩) (⟨0, 51198976000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq611) rfl
                                        have qq1879 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 51198976000, 0⟩) (⟨25599488000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1719) rfl
                                        let qq1880 := Cash.Proof.leaf ⟨0, 51198976000, 0⟩ qq611
                                        let qq1881 := Cash.Proof.leaf ⟨25599488000, 0, 0⟩ qq1719
                                        have qq1882 := Cash.Proof.mulL _ _ _ _ _ _ qq1878 qq1879 (@Cash.Proof.aj ℝ qq6 qq1880 qq1881)
                                        have qq1883 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq1884 := @Cash.Proof.cLeaf ℝ qq6 qq443 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        let qq1885 := Cash.Proof.pre (Cash.L.Lg qq47) 1 Cash.Proof.eps
                                        let qq1886 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1885
                                        have qq1887 := Cash.Proof.left0 _ _ _ _ _ qq1884 (@Cash.Proof.azl ℝ qq6 qq1886)
                                        have qq1888 := Cash.L.sqLinked _ _ _ _ _ _ qq440 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq47) qq485 qq1883 qq1887
                                        have qq1889 := @Cash.Proof.cLeaf ℝ qq6 qq1885 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1890 := Cash.Proof.both _ _ _ _ _ _ _ qq1884 qq1889 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1891 := Cash.L.negD _ _ 4 qq1890 (Cash.L.packD _ _ qq1888)
                                        have qq1892 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq1893 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1885) rfl
                                        have qq1894 := Cash.Proof.mulL _ _ _ _ _ _ qq1892 qq1893 (@Cash.Proof.aj ℝ _ qq1198 _)
                                        have qq1895 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1894 qq1891
                                        have qq1896 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1198 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1885)) Cash.Proof.Kind.eq qq1895
                                        have qq1897 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq1898 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1885) rfl
                                        have qq1899 := Cash.Proof.mulL _ _ _ _ _ _ qq1897 qq1898 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1901 := Cash.Proof.node (Cash.Proof.node qq1249 qq930) qq1383
                                        have qq1902 := @Cash.Proof.cLeaf ℝ qq6 qq1248 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1903 := Cash.Proof.left0 _ _ _ _ _ qq1902 (@Cash.Proof.azl ℝ qq6 qq961)
                                        have qq1904 := Cash.Proof.both _ _ _ _ _ _ _ qq1903 qq1382 (@Cash.Proof.azr ℝ qq6 qq961)
                                        have qq1905 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1244 qq1552 qq931 qq951 (@Cash.Proof.aj ℝ qq6 qq1249 qq1383) qq1904
                                        have qq1909 := And.right (And.right (And.right (And.right qq420)))
                                        have qq1910 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ qq3 _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _)
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.azr ℝ _ _)) qq1909
                                        have qq1912 := fun (qq1908 : Cash.L.D qq1241 6) => Cash.L.Product.conflict _ _ _ qq946 1 1 _ (Cash.L.packD _ _ qq1910) (Cash.L.packD _ _ qq1910) qq1908 rfl
                                        have qq1914 := fun (qq1907 : Cash.L.D qq1243 6) => Cash.L.Product.conflict _ _ _ qq948 _ _ _ (Cash.L.refute _ _ qq1912) (Cash.L.refute _ _ qq1912) qq1907 rfl
                                        have qq1916 := fun (qq1906 : Cash.L.D qq928 6) => Cash.L.Product.conflict _ _ _ qq951 _ 1 _ (Cash.L.refute _ _ qq1914) (Cash.L.packD _ _ qq1910) qq1906 rfl
                                        have qq1917 := @Cash.L.weaken ℝ _ qq928 1 3 rfl (Cash.L.refute _ _ qq1916)
                                        have qq1919 := fun (qq1900 : Cash.L.D qq1901 3) => Cash.L.orClash _ _ _ _ qq1905 qq1917 (@Cash.L.negD ℝ _ qq1901 _ 3 (@Cash.Proof.both ℝ _ _ qq1383 _ qq1379 _ _ _
                                          (@Cash.Proof.both ℝ _ qq1249 qq930 _ qq961 _ _ _ qq1252 qq964 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq1375 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq1900)
                                        have qq1920 := @Cash.L.unpackD ℝ qq6 qq1901 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1919)
                                        have qq1921 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1374) rfl
                                        have qq1922 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1248) rfl
                                        have qq1923 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq929) rfl
                                        have qq1924 := Cash.Proof.mulL _ _ _ _ _ _ qq1922 qq1923 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1925 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq1248
                                        let qq1926 := Cash.Proof.leaf ⟨0, 1, 4⟩ qq929
                                        let qq1927 := Cash.Proof.node qq1925 qq1926
                                        let qq1928 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq1374
                                        have qq1929 := Cash.Proof.mulL _ _ _ _ _ _ qq1924 qq1921 (@Cash.Proof.aj ℝ qq6 qq1927 qq1928)
                                        let qq1931 := Cash.Proof.node (Cash.Proof.node qq979 qq230) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1813)
                                        have qq1932 := @Cash.Proof.cLeaf ℝ qq6 qq978 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1933 := Cash.Proof.both _ _ _ _ _ _ _ qq1932 qq619 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1934 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1813)
                                        have qq1935 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq975 qq131 qq1812 qq278 (@Cash.Proof.aj ℝ qq6 qq979 qq230) (Cash.Proof.left0 _ _ _ _ _ qq1933 qq1934)
                                        have qq1936 := @Cash.L.weaken ℝ _ qq121 1 3 rfl (Cash.L.refute _ _ qq242)
                                        have qq1938 := fun (qq1930 : Cash.L.D qq1931 3) => Cash.L.orClash _ _ _ _ qq1935 qq1936 (@Cash.L.negD ℝ _ qq1931 _ 3 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _
                                          (@Cash.Proof.both ℝ _ qq979 qq230 _ _ _ _ _ qq982 qq1730 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (@Cash.Proof.cLeaf ℝ _ qq1813 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) qq1930)
                                        have qq1939 := @Cash.L.unpackD ℝ qq6 qq1931 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1938)
                                        have qq1940 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 102397952000, 0⟩) (⟨102397952000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1813) rfl
                                        have qq1941 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102397952000, 0⟩) (⟨0, 102397952000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq978) rfl
                                        have qq1942 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102397952000, 0⟩) (⟨0, 102397952000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        have qq1943 := Cash.Proof.mulL _ _ _ _ _ _ qq1941 qq1942 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq1944 := Cash.Proof.leaf ⟨0, 102397952000, 0⟩ qq978
                                        let qq1945 := Cash.Proof.node qq1944 (Cash.Proof.leaf ⟨0, 102397952000, 0⟩ qq229)
                                        let qq1946 := Cash.Proof.leaf ⟨102397952000, 0, 0⟩ qq1813
                                        have qq1947 := Cash.Proof.mulL _ _ _ _ _ _ qq1943 qq1940 (@Cash.Proof.aj ℝ qq6 qq1945 qq1946)
                                        have qq1948 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ qq1198 _ (@Cash.Proof.normAtom ℝ _ _) qq1206)
                                          (@Cash.Proof.normNeg ℝ _ _ qq927 _ (@Cash.Proof.normAtom ℝ _ _) qq963) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv qq7)))
                                        have qq1949 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ qq927 qq1198 _ _ _ qq960 qq444 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) (Cash.L.packD _ _ qq1948)
                                        have qq1950 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq927 qq1198) Cash.Proof.Kind.eq qq1949
                                        have qq1951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq926) rfl
                                        have qq1952 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 4⟩) (⟨1, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq1953 := Cash.Proof.mulL _ _ _ _ _ _ qq1951 qq1952 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq1954 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1939 qq1947) (Cash.Proof.heqMul _ _ _ qq1950 qq1953) (@Cash.Proof.both ℝ _ qq1945 qq1946 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ qq1945 _)
                                          (@Cash.Proof.ajs ℝ _ qq1946 _) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq1955 := Cash.Proof.node qq1946 qq1926
                                        have qq1956 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1926 qq1946) (@Cash.Proof.aj ℝ qq6 qq1925 qq1955)
                                        let qq1957 := Cash.Proof.node qq1925 qq1955
                                        have qq1958 := Cash.Proof.left0 _ _ _ _ _ qq1956 (@Cash.Proof.aj ℝ qq6 qq1957 qq1928)
                                        let qq1959 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq443
                                        let qq1960 := Cash.Proof.node qq1957 qq1928
                                        have qq1961 := Cash.Proof.right1 _ _ _ _ _ qq1958 (@Cash.Proof.aj ℝ qq6 qq1959 qq1960)
                                        let qq1962 := Cash.Proof.leaf ⟨1, 0, 4⟩ qq926
                                        let qq1963 := Cash.Proof.node qq1962 qq1945
                                        have qq1964 := @Cash.Proof.aj ℝ qq6 qq1963 (Cash.Proof.node qq1959 qq1960)
                                        have qq1965 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1920 qq1929) qq1954 (Cash.Proof.right1 _ _ _ _ _ qq1961 qq1964)
                                        have qq1966 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨0, 8192, 0⟩) (⟨1, 0, 4⟩) (⟨0, 40959, 4⟩) rfl
                                        let qq1967 := Cash.Proof.leaf ⟨4096, 0, 0⟩ qq1885
                                        let qq1968 := Cash.Proof.node qq1967 qq1957
                                        have qq1969 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1967 qq1957) (@Cash.Proof.aj ℝ qq6 qq1968 qq1928)
                                        let qq1970 := Cash.Proof.leaf ⟨0, 40959, 4⟩ qq443
                                        let qq1971 := Cash.Proof.node qq1968 qq1928
                                        have qq1972 := Cash.Proof.both _ _ _ _ _ _ _ qq1966 qq1969 (@Cash.Proof.aj ℝ qq6 qq1970 qq1971)
                                        have qq1973 := @Cash.Proof.aj ℝ qq6 qq1963 (Cash.Proof.node qq1970 qq1971)
                                        have qq1974 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1896 qq1899) qq1965 (Cash.Proof.right1 _ _ _ _ _ qq1972 qq1973)
                                        let qq1975 := Cash.Proof.node qq1881 qq1968
                                        have qq1976 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1881 qq1968) (@Cash.Proof.aj ℝ qq6 qq1975 qq1928)
                                        let qq1977 := Cash.Proof.node qq1975 qq1928
                                        have qq1978 := Cash.Proof.right1 _ _ _ _ _ qq1976 (@Cash.Proof.aj ℝ qq6 qq1970 qq1977)
                                        have qq1979 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq1880 qq1963) (Cash.Proof.node qq1970 qq1977)
                                        have qq1980 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1880 qq1963) qq1978 qq1979
                                        have qq1981 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1877 qq1882) qq1974 qq1980
                                        let qq1983 := Cash.Proof.pre (Cash.L.Lg qq23) 1 Cash.Proof.eps
                                        let qq1984 := Cash.Proof.node qq915 (Cash.Proof.node qq1198 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1983))
                                        have qq1985 := @Cash.Proof.cLeaf ℝ qq6 qq914 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        let qq1986 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq1983
                                        have qq1987 := Cash.Proof.left0 _ _ _ _ _ qq444 (@Cash.Proof.azl ℝ qq6 qq1986)
                                        have qq1988 := Cash.Proof.both _ _ _ _ _ _ _ qq1985 qq1987 (@Cash.Proof.azl ℝ qq6 qq1986)
                                        have qq1989 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq25) qq440 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq23) qq515
                                          (@Cash.Proof.aj ℝ qq6 qq915 qq1198) qq1988
                                        have qq1990 := @Cash.L.weaken ℝ _ qq23 1 3 rfl (Cash.L.refute _ _ qq474)
                                        have qq1991 := @Cash.Proof.cLeaf ℝ qq6 qq914 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq1992 := @Cash.Proof.cLeaf ℝ qq6 qq1983 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq1993 := Cash.Proof.both _ _ _ _ _ _ _ qq1206 qq1992 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1994 := Cash.Proof.both _ _ _ _ _ _ _ qq1991 qq1993 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq1996 := fun (qq1982 : Cash.L.D qq1984 3) => Cash.L.orClash _ _ _ _ qq1989 qq1990 (Cash.L.negD _ _ _ qq1994 qq1982)
                                        have qq1997 := @Cash.L.unpackD ℝ qq6 qq1984 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1996)
                                        have qq1998 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq914) rfl
                                        have qq1999 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq2000 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1983) rfl
                                        have qq2001 := Cash.Proof.mulL _ _ _ _ _ _ qq1999 qq2000 (@Cash.Proof.aj ℝ _ _ _)
                                        let qq2002 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq914
                                        let qq2003 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq443
                                        let qq2004 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq1983
                                        have qq2005 := @Cash.Proof.aj ℝ qq6 qq2002 (Cash.Proof.node qq2003 qq2004)
                                        have qq2006 := Cash.Proof.heqMul _ _ _ qq1997 (Cash.Proof.mulL _ _ _ _ _ _ qq1998 qq2001 qq2005)
                                        have qq2007 := @Cash.Proof.aLeaf ℝ qq6 qq1563 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2008 := @Cash.Proof.cLeaf ℝ qq6 qq1563 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2009 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq654)
                                        have qq2010 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq33) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq31) qq505 qq2007 (Cash.Proof.left0 _ _ _ _ _ qq2008 qq2009)
                                        have qq2011 := @Cash.Proof.cLeaf ℝ qq6 qq654 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2012 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1563) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq654) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1563) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq654) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2008 qq2011 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2013 := Cash.L.negD _ _ 4 qq2012 (Cash.L.packD _ _ qq2010)
                                        have qq2014 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1563) rfl
                                        have qq2015 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq654) rfl
                                        let qq2016 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq654
                                        have qq2017 := Cash.Proof.mulL _ _ _ _ _ _ qq2014 qq2015 (@Cash.Proof.aj ℝ qq6 qq1568 qq2016)
                                        have qq2018 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2017 qq2013
                                        have qq2019 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1568 qq2016) Cash.Proof.Kind.eq qq2018
                                        have qq2020 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1563) rfl
                                        have qq2021 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 256, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq654) rfl
                                        let qq2022 := Cash.Proof.leaf ⟨0, 256, 0⟩ qq1563
                                        let qq2023 := Cash.Proof.leaf ⟨128, 0, 0⟩ qq654
                                        have qq2024 := Cash.Proof.mulL _ _ _ _ _ _ qq2020 qq2021 (@Cash.Proof.aj ℝ qq6 qq2022 qq2023)
                                        have qq2025 := Cash.Proof.hadd _ _ _ _ _ qq2006 (Cash.Proof.heqMul _ _ _ qq2019 qq2024) (@Cash.Proof.left1 ℝ _ qq2002 _ _ _ _ (@Cash.Proof.both ℝ _ qq2003 qq2004 qq2022 qq2023 _ _ _
                                          (@Cash.Proof.aj ℝ _ qq2003 qq2022) (@Cash.Proof.aj ℝ _ qq2004 qq2023) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ qq2002 _))
                                        let qq2026 := Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps
                                        have qq2027 := @Cash.Proof.aLeaf ℝ qq6 qq2026 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2028 := @Cash.Proof.cLeaf ℝ qq6 qq2026 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2029 := @Cash.Proof.left1 ℝ _ qq1591 (Cash.Proof.leaf ⟨0, 2, 0⟩ qq2026) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq2026) Cash.Proof.z qq1591 qq2028 (@Cash.Proof.azr ℝ qq6 qq1591)
                                        have qq2030 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq68) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq66) qq402 qq2027 qq2029
                                        have qq2031 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨799984, 0, 4⟩) (⟨799984, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1590) rfl
                                        have qq2032 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨799984, 0, 4⟩) (⟨0, 1599968, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq2026) (@Eq.refl Bool true)
                                        let qq2033 := Cash.Proof.leaf ⟨799984, 0, 4⟩ qq1590
                                        let qq2034 := Cash.Proof.leaf ⟨0, 1599968, 4⟩ qq2026
                                        have qq2035 := Cash.Proof.mulL _ _ _ _ _ _ qq2031 qq2032 (@Cash.Proof.aj ℝ qq6 qq2033 qq2034)
                                        have qq2036 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq2030)) qq2035
                                        have qq2037 := @Cash.Proof.aLeaf ℝ qq6 qq1885 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2038 := @Cash.Proof.cLeaf ℝ qq6 qq1885 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2039 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq841)
                                        have qq2040 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq47) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq45) qq487 qq2037 (Cash.Proof.left0 _ _ _ _ _ qq2038 qq2039)
                                        have qq2041 := @Cash.Proof.cLeaf ℝ qq6 qq841 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2042 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1885) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq841) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1885) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq841) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2038 qq2041 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2043 := Cash.L.negD _ _ 4 qq2042 (Cash.L.packD _ _ qq2040)
                                        have qq2044 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1885) rfl
                                        have qq2045 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq841) rfl
                                        let qq2046 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq841
                                        have qq2047 := Cash.Proof.mulL _ _ _ _ _ _ qq2044 qq2045 (@Cash.Proof.aj ℝ qq6 qq1886 qq2046)
                                        have qq2048 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2047 qq2043
                                        have qq2049 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1886 qq2046) Cash.Proof.Kind.eq qq2048
                                        have qq2050 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1885) rfl
                                        have qq2051 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq841) rfl
                                        let qq2052 := Cash.Proof.leaf ⟨0, 4096, 0⟩ qq1885
                                        let qq2053 := Cash.Proof.leaf ⟨2048, 0, 0⟩ qq841
                                        have qq2054 := Cash.Proof.mulL _ _ _ _ _ _ qq2050 qq2051 (@Cash.Proof.aj ℝ qq6 qq2052 qq2053)
                                        have qq2055 := Cash.Proof.hadd _ _ _ _ _ qq2036 (Cash.Proof.heqMul _ _ _ qq2049 qq2054) (@Cash.Proof.left0 ℝ _ qq2033 qq2034 _ _ _ (@Cash.Proof.right1 ℝ _ qq2052 qq2053 qq2033 _ _
                                          (@Cash.Proof.aj ℝ _ qq2033 qq2053) (@Cash.Proof.aj ℝ _ qq2052 _)) (@Cash.Proof.aj ℝ _ _ qq2034))
                                        have qq2056 := @Cash.Proof.aLeaf ℝ qq6 qq1391 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2057 := @Cash.Proof.cLeaf ℝ qq6 qq1391 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2058 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1798)
                                        have qq2059 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq74) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq72) qq395 qq2056 (Cash.Proof.left0 _ _ _ _ _ qq2057 qq2058)
                                        have qq2060 := @Cash.Proof.cLeaf ℝ qq6 qq1798 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2061 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1391) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1798) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1391) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq1798) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2057 qq2060 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2062 := Cash.L.negD _ _ 4 qq2061 (Cash.L.packD _ _ qq2059)
                                        have qq2063 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1391) rfl
                                        have qq2064 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1798) rfl
                                        let qq2065 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1798
                                        have qq2066 := Cash.Proof.mulL _ _ _ _ _ _ qq2063 qq2064 (@Cash.Proof.aj ℝ qq6 qq1396 qq2065)
                                        have qq2067 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2066 qq2062
                                        have qq2068 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1396 qq2065) Cash.Proof.Kind.eq qq2067
                                        have qq2069 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12799744, 4⟩) (⟨0, 12799744, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1391) rfl
                                        have qq2070 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12799744, 4⟩) (⟨6399872, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1798) rfl
                                        let qq2071 := Cash.Proof.leaf ⟨0, 12799744, 4⟩ qq1391
                                        let qq2072 := Cash.Proof.leaf ⟨6399872, 0, 4⟩ qq1798
                                        have qq2073 := Cash.Proof.mulL _ _ _ _ _ _ qq2069 qq2070 (@Cash.Proof.aj ℝ qq6 qq2071 qq2072)
                                        let qq2074 := Cash.Proof.node qq2033 qq2053
                                        let qq2075 := Cash.Proof.node qq2074 qq2072
                                        have qq2076 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2074 qq2072) (@Cash.Proof.aj ℝ qq6 qq2052 qq2075)
                                        let qq2077 := Cash.Proof.node qq2052 qq2075
                                        have qq2078 := Cash.Proof.left0 _ _ _ _ _ qq2076 (@Cash.Proof.aj ℝ qq6 qq2077 qq2034)
                                        have qq2079 := @Cash.Proof.aj ℝ qq6 qq2071 (Cash.Proof.node qq2077 qq2034)
                                        have qq2080 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2055 (Cash.Proof.heqMul _ _ _ qq2068 qq2073) (Cash.Proof.right1 _ _ _ _ _ qq2078 qq2079)
                                        let qq2081 := Cash.Proof.node qq2004 qq2023
                                        let qq2082 := Cash.Proof.node qq2081 qq2075
                                        have qq2083 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2081 qq2075) (@Cash.Proof.aj ℝ qq6 qq2052 qq2082)
                                        let qq2084 := Cash.Proof.node qq2052 qq2082
                                        have qq2085 := Cash.Proof.right0 _ _ _ _ _ qq2083 (@Cash.Proof.aj ℝ qq6 qq2084 qq2034)
                                        let qq2086 := Cash.Proof.node qq2003 qq2022
                                        let qq2087 := Cash.Proof.node qq2084 qq2034
                                        have qq2088 := Cash.Proof.left1 _ _ _ _ _ qq2085 (@Cash.Proof.aj ℝ qq6 qq2086 qq2087)
                                        let qq2089 := Cash.Proof.node qq2002 qq2071
                                        have qq2090 := @Cash.Proof.aj ℝ qq6 qq2089 (Cash.Proof.node qq2086 qq2087)
                                        have qq2091 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2002 qq2071) qq2088 qq2090
                                        have qq2092 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq2025 qq2080 qq2091
                                        let qq2094 := Cash.Proof.node qq845 (Cash.Proof.node qq1198 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1153))
                                        have qq2095 := @Cash.Proof.cLeaf ℝ qq6 qq844 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq2096 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1153)
                                        have qq2097 := Cash.Proof.both _ _ _ _ _ _ _ qq2095 (Cash.Proof.left0 _ _ _ _ _ qq444 qq2096) qq2096
                                        have qq2098 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq43) qq440 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq41) qq492
                                          (@Cash.Proof.aj ℝ qq6 qq845 qq1198) qq2097
                                        have qq2099 := @Cash.L.weaken ℝ _ qq41 1 3 rfl (Cash.L.refute _ _ qq456)
                                        have qq2100 := @Cash.Proof.cLeaf ℝ qq6 qq844 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2101 := @Cash.Proof.cLeaf ℝ qq6 qq1153 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq2102 := @Cash.Proof.both ℝ _ qq1198 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1153) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq443) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1153) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq1206 qq2101
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2103 := Cash.Proof.both _ _ _ _ _ _ _ qq2100 qq2102 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2105 := fun (qq2093 : Cash.L.D qq2094 3) => Cash.L.orClash _ _ _ _ qq2098 qq2099 (Cash.L.negD _ _ _ qq2103 qq2093)
                                        have qq2106 := @Cash.L.unpackD ℝ qq6 qq2094 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2105)
                                        have qq2107 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq844) rfl
                                        have qq2108 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq2109 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1153) rfl
                                        let qq2110 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq443
                                        let qq2111 := Cash.Proof.leaf ⟨1024, 0, 0⟩ qq1153
                                        have qq2112 := Cash.Proof.mulL _ _ _ _ _ _ qq2108 qq2109 (@Cash.Proof.aj ℝ qq6 qq2110 qq2111)
                                        let qq2113 := Cash.Proof.leaf ⟨0, 1024, 0⟩ qq844
                                        have qq2114 := @Cash.Proof.aj ℝ qq6 qq2113 (Cash.Proof.node qq2110 qq2111)
                                        have qq2115 := Cash.Proof.heqMul _ _ _ qq2106 (Cash.Proof.mulL _ _ _ _ _ _ qq2107 qq2112 qq2114)
                                        have qq2116 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨0, 16, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1040, 0⟩) rfl
                                        let qq2117 := Cash.Proof.leaf ⟨0, 1040, 0⟩ qq443
                                        have qq2118 := Cash.Proof.left0 _ _ _ _ _ qq2116 (@Cash.Proof.aj ℝ qq6 qq2117 qq2022)
                                        let qq2119 := Cash.Proof.node qq2082 qq2111
                                        have qq2120 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2082 qq2111) (@Cash.Proof.aj ℝ qq6 qq2052 qq2119)
                                        let qq2121 := Cash.Proof.node qq2052 qq2119
                                        have qq2122 := Cash.Proof.left0 _ _ _ _ _ qq2120 (@Cash.Proof.aj ℝ qq6 qq2121 qq2034)
                                        let qq2123 := Cash.Proof.node qq2117 qq2022
                                        let qq2124 := Cash.Proof.node qq2121 qq2034
                                        have qq2125 := Cash.Proof.both _ _ _ _ _ _ _ qq2118 qq2122 (@Cash.Proof.aj ℝ qq6 qq2123 qq2124)
                                        have qq2126 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2113 qq2089) (Cash.Proof.node qq2123 qq2124)
                                        have qq2127 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq2089 qq2113) qq2125 qq2126
                                        have qq2128 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq2092 qq2115 qq2127
                                        let qq2129 := Cash.Proof.node qq2002 qq1962
                                        have qq2130 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1962 qq2002) (@Cash.Proof.aj ℝ qq6 qq2129 qq1945)
                                        let qq2131 := Cash.Proof.node qq2129 qq1945
                                        have qq2132 := Cash.Proof.right0 _ _ _ _ _ qq2130 (@Cash.Proof.aj ℝ qq6 qq2131 qq2071)
                                        let qq2133 := Cash.Proof.node qq1880 qq2113
                                        have qq2134 := @Cash.Proof.aj ℝ qq6 qq2133 (Cash.Proof.node qq2131 qq2071)
                                        have qq2135 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1880 qq2113) qq2132 qq2134
                                        have qq2136 := @Cash.Proof.cLeaf ℝ qq6 qq1885 (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
                                        have qq2137 := @Cash.Proof.left0 ℝ _ qq1967 qq1957 qq2052 Cash.Proof.z qq1957 qq2136 (@Cash.Proof.azl ℝ qq6 qq1957)
                                        let qq2138 := Cash.Proof.node qq1881 qq1957
                                        have qq2139 := @Cash.Proof.left1 ℝ _ qq1881 qq1968 qq2052 qq1957 qq2138 qq2137 (@Cash.Proof.aj ℝ qq6 qq1881 qq1957)
                                        have qq2140 := Cash.Proof.right0 _ _ _ _ _ qq2139 (@Cash.Proof.aj ℝ qq6 qq2138 qq2119)
                                        let qq2141 := Cash.Proof.node qq2138 qq2119
                                        let qq2142 := Cash.Proof.node qq1928 qq2034
                                        have qq2143 := Cash.Proof.both _ _ _ _ _ _ _ qq2140 (@Cash.Proof.aj ℝ qq6 qq1928 qq2034) (@Cash.Proof.aj ℝ qq6 qq2141 qq2142)
                                        have qq2144 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨0, 40959, 4⟩) (⟨0, 1040, 0⟩) (⟨0, 46159, 4⟩) rfl
                                        let qq2145 := Cash.Proof.leaf ⟨0, 46159, 4⟩ qq443
                                        have qq2146 := Cash.Proof.right0 _ _ _ _ _ qq2144 (@Cash.Proof.aj ℝ qq6 qq2145 qq2022)
                                        have qq2147 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2145 qq2022) (Cash.Proof.node qq2141 qq2142)
                                        have qq2148 := Cash.Proof.both _ _ _ _ _ _ _ qq2146 qq2143 qq2147
                                        have qq2149 := Cash.Proof.both _ _ _ _ _ _ _ qq2135 qq2148 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2150 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1981 qq2128 qq2149
                                        have qq2151 := @Cash.Proof.aLeaf ℝ qq6 qq1983 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2152 := @Cash.Proof.cLeaf ℝ qq6 qq1983 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2153 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1093)
                                        have qq2154 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq23) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq21) qq518 qq2151 (Cash.Proof.left0 _ _ _ _ _ qq2152 qq2153)
                                        have qq2155 := @Cash.Proof.cLeaf ℝ qq6 qq1093 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2156 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1983) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1093) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1983) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq1093) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2152 qq2155 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2157 := Cash.L.negD _ _ 4 qq2156 (Cash.L.packD _ _ qq2154)
                                        have qq2158 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1983) rfl
                                        have qq2159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1093) rfl
                                        let qq2160 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1093
                                        have qq2161 := Cash.Proof.mulL _ _ _ _ _ _ qq2158 qq2159 (@Cash.Proof.aj ℝ qq6 qq1986 qq2160)
                                        have qq2162 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2161 qq2157
                                        have qq2163 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1986 qq2160) Cash.Proof.Kind.eq qq2162
                                        have qq2164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1983) rfl
                                        have qq2165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1093) rfl
                                        let qq2166 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq1983
                                        let qq2167 := Cash.Proof.leaf ⟨8, 0, 0⟩ qq1093
                                        have qq2168 := Cash.Proof.mulL _ _ _ _ _ _ qq2164 qq2165 (@Cash.Proof.aj ℝ qq6 qq2166 qq2167)
                                        have qq2169 := @Cash.Proof.aLeaf ℝ qq6 qq1589 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2170 := @Cash.Proof.cLeaf ℝ qq6 qq1589 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2171 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1690)
                                        have qq2172 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq64) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq62) qq408 qq2169 (Cash.Proof.left0 _ _ _ _ _ qq2170 qq2171)
                                        have qq2173 := @Cash.Proof.cLeaf ℝ qq6 qq1690 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2174 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1589) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1690) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1589) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq1690) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2170 qq2173 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2175 := Cash.L.negD _ _ 4 qq2174 (Cash.L.packD _ _ qq2172)
                                        have qq2176 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1589) rfl
                                        have qq2177 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1690) rfl
                                        let qq2178 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq1690
                                        have qq2179 := Cash.Proof.mulL _ _ _ _ _ _ qq2176 qq2177 (@Cash.Proof.aj ℝ qq6 qq1594 qq2178)
                                        have qq2180 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2179 qq2175
                                        have qq2181 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1594 qq2178) Cash.Proof.Kind.eq qq2180
                                        have qq2182 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 799984, 4⟩) (⟨0, 799984, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1589) rfl
                                        have qq2183 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 799984, 4⟩) (⟨399992, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1690) rfl
                                        let qq2184 := Cash.Proof.leaf ⟨0, 799984, 4⟩ qq1589
                                        let qq2185 := Cash.Proof.leaf ⟨399992, 0, 4⟩ qq1690
                                        have qq2186 := Cash.Proof.mulL _ _ _ _ _ _ qq2182 qq2183 (@Cash.Proof.aj ℝ qq6 qq2184 qq2185)
                                        have qq2189 := fun (qq2187 : Cash.L.D qq446 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq52) qq440 qq442 qq445 _ _ 6 _ (Cash.L.refute _ _ qq436)
                                          (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq439 (Cash.L.packD _ _ qq437)) qq2187 rfl
                                        have qq2190 := @Cash.Proof.cLeaf ℝ qq6 qq431 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2191 := Cash.Proof.both _ _ _ _ _ _ _ qq2190 qq444 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2192 := Cash.L.negD _ _ _ qq2191 (Cash.L.refute _ _ qq2189)
                                        have qq2193 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq431) qq1198) Cash.Proof.Kind.ge qq2192
                                        have qq2194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨49999, 0, 4⟩) (⟨0, 49999, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq431) rfl
                                        have qq2195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨49999, 0, 4⟩) (⟨49999, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq443) rfl
                                        have qq2196 := Cash.Proof.mulL _ _ _ _ _ _ qq2194 qq2195 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2197 := Cash.Proof.hmul _ _ _ _ _ qq2193 (@Cash.Proof.hpos ℝ qq6 (⟨49999, 0, 4⟩) rfl) qq2196
                                        have qq2198 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq2181 qq2186) qq2197 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq2184 qq2185 _ _ _
                                          (@Cash.Proof.ajs ℝ _ qq2184 _) (@Cash.Proof.aj ℝ _ _ qq2185)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq2199 := Cash.Proof.node qq2167 qq2185
                                        have qq2200 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2167 qq2185) (@Cash.Proof.aj ℝ qq6 qq2166 qq2199)
                                        let qq2201 := Cash.Proof.node (Cash.Proof.leaf ⟨49999, 0, 4⟩ qq443) qq2184
                                        let qq2202 := Cash.Proof.node qq2166 qq2199
                                        have qq2203 := Cash.Proof.right1 _ _ _ _ _ qq2200 (@Cash.Proof.aj ℝ qq6 qq2201 qq2202)
                                        let qq2204 := Cash.Proof.leaf ⟨0, 49999, 4⟩ qq431
                                        have qq2205 := @Cash.Proof.aj ℝ qq6 qq2204 (Cash.Proof.node qq2201 qq2202)
                                        have qq2206 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ qq2163 qq2168) qq2198 (Cash.Proof.right1 _ _ _ _ _ qq2203 qq2205)
                                        have qq2207 := @Cash.Proof.aLeaf ℝ qq6 qq1801 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2208 := @Cash.Proof.cLeaf ℝ qq6 qq1801 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2209 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2026)
                                        have qq2210 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq70) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq68) qq400 qq2207 (Cash.Proof.left0 _ _ _ _ _ qq2208 qq2209)
                                        have qq2211 := @Cash.Proof.cLeaf ℝ qq6 qq2026 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2212 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1801) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq2026) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1801) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq2026) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2208 qq2211 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2213 := Cash.L.negD _ _ 4 qq2212 (Cash.L.packD _ _ qq2210)
                                        have qq2214 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1801) rfl
                                        have qq2215 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq2026) rfl
                                        let qq2216 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq2026
                                        have qq2217 := Cash.Proof.mulL _ _ _ _ _ _ qq2214 qq2215 (@Cash.Proof.aj ℝ qq6 qq1802 qq2216)
                                        have qq2218 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2217 qq2213
                                        have qq2219 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1802 qq2216) Cash.Proof.Kind.eq qq2218
                                        have qq2220 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199936, 4⟩) (⟨0, 3199936, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq1801) rfl
                                        have qq2221 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3199936, 4⟩) (⟨1599968, 0, 4⟩) (@Cash.Proof.epsR ℝ qq6 qq2026) rfl
                                        let qq2222 := Cash.Proof.leaf ⟨0, 3199936, 4⟩ qq1801
                                        let qq2223 := Cash.Proof.leaf ⟨1599968, 0, 4⟩ qq2026
                                        have qq2224 := Cash.Proof.mulL _ _ _ _ _ _ qq2220 qq2221 (@Cash.Proof.aj ℝ qq6 qq2222 qq2223)
                                        let qq2226 := Cash.Proof.node (Cash.Proof.node qq565 qq230) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq828)
                                        have qq2227 := @Cash.Proof.cLeaf ℝ qq6 qq564 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq2228 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ qq564) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq229) qq565 qq230 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2227 qq619
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2229 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq828)
                                        have qq2230 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq560 qq131 qq826 qq301 (@Cash.Proof.aj ℝ qq6 qq565 qq230) (Cash.Proof.left0 _ _ _ _ _ qq2228 qq2229)
                                        have qq2231 := @Cash.L.weaken ℝ _ qq103 1 3 rfl (Cash.L.refute _ _ qq260)
                                        have qq2232 := @Cash.Proof.cLeaf ℝ qq6 qq828 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
                                        have qq2233 := @Cash.Proof.cLeaf ℝ qq6 qq564 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2234 := @Cash.Proof.both ℝ _ qq565 qq230 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq564) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq229) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2233 qq1730
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2235 := Cash.Proof.both _ _ _ _ _ _ _ qq2234 qq2232 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2237 := fun (qq2225 : Cash.L.D qq2226 3) => Cash.L.orClash _ _ _ _ qq2230 qq2231 (Cash.L.negD _ _ _ qq2235 qq2225)
                                        have qq2238 := @Cash.L.unpackD ℝ qq6 qq2226 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq2237)
                                        have qq2239 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1599968000, 0⟩) (⟨1599968000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq828) rfl
                                        have qq2240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599968000, 0⟩) (⟨0, 1599968000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq564) rfl
                                        have qq2241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1599968000, 0⟩) (⟨0, 1599968000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq229) rfl
                                        let qq2242 := Cash.Proof.leaf ⟨0, 1599968000, 0⟩ qq564
                                        let qq2243 := Cash.Proof.leaf ⟨0, 1599968000, 0⟩ qq229
                                        have qq2244 := Cash.Proof.mulL _ _ _ _ _ _ qq2240 qq2241 (@Cash.Proof.aj ℝ qq6 qq2242 qq2243)
                                        let qq2245 := Cash.Proof.leaf ⟨1599968000, 0, 0⟩ qq828
                                        have qq2246 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2242 qq2243) qq2245
                                        have qq2247 := Cash.Proof.heqMul _ _ _ qq2238 (Cash.Proof.mulL _ _ _ _ _ _ qq2244 qq2239 qq2246)
                                        have qq2248 := @Cash.Proof.aLeaf ℝ qq6 qq1718 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2249 := @Cash.Proof.cLeaf ℝ qq6 qq1718 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                                        have qq2250 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq772)
                                        have qq2251 := Cash.L.sqLinked _ _ _ _ _ _ qq1723 qq770 qq291 qq2248 (Cash.Proof.left0 _ _ _ _ _ qq2249 qq2250)
                                        have qq2252 := @Cash.Proof.cLeaf ℝ qq6 qq772 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                                        have qq2253 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ qq1718) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq772) (Cash.Proof.leaf ⟨2, 0, 0⟩ qq1718) (Cash.Proof.leaf
                                          ⟨0, 1, 0⟩ qq772) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2249 qq2252 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2254 := Cash.L.negD _ _ 4 qq2253 (Cash.L.packD _ _ qq2251)
                                        have qq2255 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1718) rfl
                                        have qq2256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq772) rfl
                                        let qq2257 := Cash.Proof.leaf ⟨0, 1, 1⟩ qq772
                                        have qq2258 := Cash.Proof.mulL _ _ _ _ _ _ qq2255 qq2256 (@Cash.Proof.aj ℝ qq6 qq1725 qq2257)
                                        have qq2259 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq2258 qq2254
                                        have qq2260 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1725 qq2257) Cash.Proof.Kind.eq qq2259
                                        have qq2261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25599488000, 0⟩) (⟨0, 25599488000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1718) rfl
                                        have qq2262 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25599488000, 0⟩) (⟨12799744000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq772) rfl
                                        let qq2263 := Cash.Proof.leaf ⟨0, 25599488000, 0⟩ qq1718
                                        let qq2264 := Cash.Proof.leaf ⟨12799744000, 0, 0⟩ qq772
                                        have qq2265 := Cash.Proof.mulL _ _ _ _ _ _ qq2261 qq2262 (@Cash.Proof.aj ℝ qq6 qq2263 qq2264)
                                        have qq2266 := Cash.Proof.hadd _ _ _ _ _ qq2247 (Cash.Proof.heqMul _ _ _ qq2260 qq2265) (@Cash.Proof.left1 ℝ _ _ qq2245 _ _ _ (@Cash.Proof.right1 ℝ _ qq2263 qq2264 qq2245 _ _
                                          (@Cash.Proof.aj ℝ _ qq2245 qq2264) (@Cash.Proof.aj ℝ _ qq2263 _)) (@Cash.Proof.aj ℝ _ _ _))
                                        have qq2267 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq2219 qq2224) qq2266 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ qq2222 qq2223 qq2263 _ _ _ _
                                          (@Cash.Proof.ajs ℝ _ qq2222 qq2263) (@Cash.Proof.aj ℝ _ qq2223 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
                                        let qq2268 := Cash.Proof.node qq2243 qq2204
                                        have qq2269 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq2204 qq2243) (@Cash.Proof.aj ℝ qq6 qq2242 qq2268)
                                        let qq2270 := Cash.Proof.node qq2263 qq2222
                                        let qq2271 := Cash.Proof.node qq2245 qq2264
                                        let qq2272 := Cash.Proof.node qq2223 qq2271
                                        let qq2273 := Cash.Proof.node qq2199 qq2272
                                        have qq2274 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2199 qq2272) (@Cash.Proof.aj ℝ qq6 qq2166 qq2273)
                                        let qq2275 := Cash.Proof.node qq2201 qq2270
                                        let qq2276 := Cash.Proof.node qq2166 qq2273
                                        have qq2277 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq2201 qq2270) qq2274 (@Cash.Proof.aj ℝ qq6 qq2275 qq2276)
                                        have qq2278 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2242 qq2268) (Cash.Proof.node qq2275 qq2276)
                                        have qq2279 := Cash.Proof.both _ _ _ _ _ _ _ qq2269 qq2277 qq2278
                                        have qq2280 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq2206 qq2267 qq2279
                                        have qq2281 := @Cash.Proof.aLeaf ℝ qq6 qq229 (⟨0, 102397952000, 0⟩) (⟨0, 1599968000, 0⟩) (⟨0, 103997920000, 0⟩) rfl
                                        let qq2282 := Cash.Proof.leaf ⟨0, 103997920000, 0⟩ qq229
                                        have qq2283 := Cash.Proof.left1 _ _ _ _ _ qq2281 (@Cash.Proof.aj ℝ qq6 qq1944 qq2282)
                                        let qq2284 := Cash.Proof.node qq1944 qq2282
                                        have qq2285 := Cash.Proof.left1 _ _ _ _ _ qq2283 (@Cash.Proof.aj ℝ qq6 qq2129 qq2284)
                                        let qq2286 := Cash.Proof.node qq2129 qq2284
                                        have qq2287 := Cash.Proof.right0 _ _ _ _ _ qq2285 (@Cash.Proof.aj ℝ qq6 qq2286 qq2204)
                                        let qq2288 := Cash.Proof.node qq2286 qq2204
                                        have qq2289 := Cash.Proof.left0 _ _ _ _ _ qq2287 (@Cash.Proof.aj ℝ qq6 qq2288 qq2071)
                                        have qq2290 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2242 qq2133) (Cash.Proof.node qq2288 qq2071)
                                        have qq2291 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq2133 qq2242) qq2289 qq2290
                                        have qq2292 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨0, 46159, 4⟩) (⟨49999, 0, 4⟩) (⟨768, 0, 0⟩) rfl
                                        let qq2293 := Cash.Proof.leaf ⟨768, 0, 0⟩ qq443
                                        have qq2294 := Cash.Proof.left0 _ _ _ _ _ qq2292 (@Cash.Proof.aj ℝ qq6 qq2293 qq2022)
                                        let qq2295 := Cash.Proof.node qq2293 qq2022
                                        have qq2296 := Cash.Proof.right0 _ _ _ _ _ qq2294 (@Cash.Proof.aj ℝ qq6 qq2295 qq2184)
                                        have qq2297 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2295 qq2184) qq2270
                                        have qq2298 := @Cash.Proof.cLeaf ℝ qq6 qq1983 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                        have qq2299 := @Cash.Proof.left0 ℝ _ qq2004 qq2023 qq2166 Cash.Proof.z qq2023 qq2298 (@Cash.Proof.azl ℝ qq6 qq2023)
                                        let qq2300 := Cash.Proof.node qq2023 qq2075
                                        have qq2301 := @Cash.Proof.left0 ℝ _ qq2081 qq2075 qq2166 qq2023 qq2300 qq2299 (@Cash.Proof.aj ℝ qq6 qq2023 qq2075)
                                        have qq2302 := Cash.Proof.left0 _ _ _ _ _ qq2301 (@Cash.Proof.aj ℝ qq6 qq2300 qq2111)
                                        let qq2303 := Cash.Proof.node qq2300 qq2111
                                        have qq2304 := Cash.Proof.left1 _ _ _ _ _ qq2302 (@Cash.Proof.aj ℝ qq6 qq2138 qq2303)
                                        have qq2305 := @Cash.Proof.cLeaf ℝ qq6 qq2026 (⟨0, 1599968, 4⟩) (⟨1599968, 0, 4⟩) rfl
                                        have qq2306 := @Cash.Proof.right0 ℝ _ qq2223 qq2271 qq2034 Cash.Proof.z qq2271 qq2305 (@Cash.Proof.azl ℝ qq6 qq2271)
                                        let qq2307 := Cash.Proof.node qq2185 qq1928
                                        have qq2308 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1928 qq2185) (@Cash.Proof.aj ℝ qq6 qq2167 qq2307)
                                        let qq2309 := Cash.Proof.node qq2167 qq2307
                                        have qq2310 := Cash.Proof.both _ _ _ _ _ _ _ qq2308 qq2306 (@Cash.Proof.aj ℝ qq6 qq2309 qq2271)
                                        have qq2311 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2138 qq2303) (Cash.Proof.node qq2309 qq2271)
                                        have qq2312 := Cash.Proof.both _ _ _ _ _ _ _ qq2304 qq2310 qq2311
                                        have qq2313 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2296 qq2297) qq2312 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2314 := Cash.Proof.both _ _ _ _ _ _ _ qq2291 qq2313 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2315 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq2150 qq2280 qq2314
                                        have qq2316 := @Cash.Proof.aLeaf ℝ qq6 qq229 (⟨0, 25599488000, 0⟩) (⟨0, 103997920000, 0⟩) (⟨0, 129597408000, 0⟩) rfl
                                        let qq2317 := Cash.Proof.leaf ⟨0, 129597408000, 0⟩ qq229
                                        have qq2318 := Cash.Proof.right1 _ _ _ _ _ qq2316 (@Cash.Proof.aj ℝ qq6 qq1944 qq2317)
                                        let qq2319 := Cash.Proof.node qq1944 qq2317
                                        have qq2320 := Cash.Proof.left0 _ _ _ _ _ qq2318 (@Cash.Proof.aj ℝ qq6 qq2319 qq1634)
                                        let qq2321 := Cash.Proof.node qq2319 qq1634
                                        have qq2322 := Cash.Proof.right1 _ _ _ _ _ qq2320 (@Cash.Proof.aj ℝ qq6 qq2129 qq2321)
                                        let qq2323 := Cash.Proof.node qq2129 qq2321
                                        have qq2324 := Cash.Proof.right0 _ _ _ _ _ qq2322 (@Cash.Proof.aj ℝ qq6 qq2323 qq2204)
                                        let qq2325 := Cash.Proof.node qq1843 qq2071
                                        have qq2326 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ qq6 qq1843 qq2071) (@Cash.Proof.aj ℝ qq6 qq1679 qq2325)
                                        let qq2327 := Cash.Proof.node qq2323 qq2204
                                        let qq2328 := Cash.Proof.node qq1679 qq2325
                                        have qq2329 := Cash.Proof.both _ _ _ _ _ _ _ qq2324 qq2326 (@Cash.Proof.aj ℝ qq6 qq2327 qq2328)
                                        let qq2330 := Cash.Proof.node qq2242 qq1771
                                        have qq2331 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1771 qq2242) (@Cash.Proof.aj ℝ qq6 qq2330 qq1791)
                                        let qq2332 := Cash.Proof.node qq1880 qq1674
                                        have qq2333 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq6 qq1674 qq1880) (@Cash.Proof.aj ℝ qq6 qq2332 qq2113)
                                        let qq2334 := Cash.Proof.node qq2330 qq1791
                                        let qq2335 := Cash.Proof.node qq2332 qq2113
                                        have qq2336 := Cash.Proof.both _ _ _ _ _ _ _ qq2331 qq2333 (@Cash.Proof.aj ℝ qq6 qq2334 qq2335)
                                        have qq2337 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2334 qq2335) (Cash.Proof.node qq2327 qq2328)
                                        have qq2338 := Cash.Proof.both _ _ _ _ _ _ _ qq2336 qq2329 qq2337
                                        have qq2339 := @Cash.Proof.cLeaf ℝ qq6 qq1589 (⟨799984, 0, 4⟩) (⟨0, 799984, 4⟩) rfl
                                        have qq2340 := @Cash.Proof.aLeaf ℝ qq6 qq443 (⟨0, 256, 0⟩) (⟨768, 0, 0⟩) (⟨512, 0, 0⟩) rfl
                                        have qq2341 := @Cash.Proof.cLeaf ℝ qq6 qq1563 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
                                        have qq2342 := Cash.Proof.both _ _ _ _ _ _ _ qq2340 qq2341 (@Cash.Proof.azr ℝ _ _)
                                        let qq2343 := Cash.Proof.leaf ⟨512, 0, 0⟩ qq443
                                        have qq2344 := Cash.Proof.both _ _ _ _ _ _ _ qq2342 qq2339 (@Cash.Proof.azr ℝ qq6 qq2343)
                                        have qq2345 := Cash.Proof.left0 _ _ _ _ _ qq2344 (@Cash.Proof.aj ℝ qq6 qq2343 qq1675)
                                        have qq2346 := @Cash.Proof.cLeaf ℝ qq6 qq1718 (⟨25599488000, 0, 0⟩) (⟨0, 25599488000, 0⟩) rfl
                                        have qq2347 := @Cash.Proof.left1 ℝ _ qq1747 qq1743 qq2263 Cash.Proof.z qq1747 qq2346 (@Cash.Proof.azr ℝ qq6 qq1747)
                                        have qq2348 := @Cash.Proof.cLeaf ℝ qq6 qq1801 (⟨3199936, 0, 4⟩) (⟨0, 3199936, 4⟩) rfl
                                        have qq2349 := @Cash.Proof.left1 ℝ _ qq1825 qq1807 qq2222 Cash.Proof.z qq1825 qq2348 (@Cash.Proof.azr ℝ qq6 qq1825)
                                        have qq2350 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node qq1825 qq1807) qq1820 qq2222 qq1825 (Cash.Proof.node qq1825 qq1820) qq2349 (@Cash.Proof.aj ℝ qq6 qq1825 qq1820)
                                        have qq2351 := @Cash.Proof.aj ℝ qq6 qq1747 (Cash.Proof.node qq1825 qq1820)
                                        have qq2352 := Cash.Proof.both _ _ _ _ _ _ _ qq2347 qq2350 qq2351
                                        have qq2353 := Cash.Proof.both _ _ _ _ _ _ _ qq2345 qq2352 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2354 := @Cash.Proof.cLeaf ℝ qq6 qq1719 (⟨0, 25599488000, 0⟩) (⟨25599488000, 0, 0⟩) rfl
                                        have qq2355 := @Cash.Proof.cLeaf ℝ qq6 qq1813 (⟨0, 102397952000, 0⟩) (⟨102397952000, 0, 0⟩) rfl
                                        have qq2356 := @Cash.Proof.right0 ℝ _ qq1946 qq1926 qq1821 Cash.Proof.z qq1926 qq2355 (@Cash.Proof.azl ℝ qq6 qq1926)
                                        have qq2357 := @Cash.Proof.right1 ℝ _ qq1925 qq1955 qq1821 qq1926 qq1927 qq2356 (@Cash.Proof.aj ℝ qq6 qq1925 qq1926)
                                        have qq2358 := @Cash.Proof.both ℝ _ qq1744 qq1821 qq1881 qq1957 Cash.Proof.z qq1927 qq1927 qq2354 qq2357 (@Cash.Proof.azl ℝ qq6 qq1927)
                                        have qq2359 := @Cash.Proof.cLeaf ℝ qq6 qq1590 (⟨0, 799984, 4⟩) (⟨799984, 0, 4⟩) rfl
                                        have qq2360 := @Cash.Proof.right0 ℝ _ qq2033 qq2053 qq1610 Cash.Proof.z qq2053 qq2359 (@Cash.Proof.azl ℝ qq6 qq2053)
                                        have qq2361 := @Cash.Proof.cLeaf ℝ qq6 qq1798 (⟨0, 6399872, 4⟩) (⟨6399872, 0, 4⟩) rfl
                                        have qq2362 := @Cash.Proof.both ℝ _ qq1610 qq1808 qq2074 qq2072 qq2053 Cash.Proof.z qq2053 qq2360 qq2361 (@Cash.Proof.azr ℝ qq6 qq2053)
                                        have qq2363 := @Cash.Proof.right1 ℝ _ qq2023 qq2075 qq1857 qq2053 (Cash.Proof.node qq2023 qq2053) qq2362 (@Cash.Proof.aj ℝ qq6 qq2023 qq2053)
                                        have qq2364 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2023 qq2053) qq2111
                                        have qq2365 := Cash.Proof.both _ _ _ _ _ _ _ qq2358 (Cash.Proof.right0 _ _ _ _ _ qq2363 qq2364) (@Cash.Proof.aj ℝ _ qq1927 _)
                                        have qq2366 := @Cash.Proof.cLeaf ℝ qq6 qq1690 (⟨0, 399992, 4⟩) (⟨399992, 0, 4⟩) rfl
                                        have qq2367 := @Cash.Proof.aLeaf ℝ qq6 qq1374 (⟨4, 0, 4⟩) (⟨1, 0, 4⟩) (⟨1, 0, 0⟩) rfl
                                        have qq2368 := @Cash.Proof.both ℝ _ qq1698 qq1559 qq2185 qq1928 Cash.Proof.z qq1383 qq1383 qq2366 qq2367 (@Cash.Proof.azl ℝ qq6 qq1383)
                                        have qq2369 := @Cash.Proof.right1 ℝ _ qq2167 qq2307 qq1860 qq1383 (Cash.Proof.node qq2167 qq1383) qq2368 (@Cash.Proof.aj ℝ qq6 qq2167 qq1383)
                                        have qq2370 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node qq2167 qq1383) qq2271
                                        have qq2371 := Cash.Proof.both _ _ _ _ _ _ _ qq2365 (Cash.Proof.right0 _ _ _ _ _ qq2369 qq2370) (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2372 := Cash.Proof.both _ _ _ _ _ _ _ qq2353 qq2371 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2373 := Cash.Proof.both _ _ _ _ _ _ _ qq2338 qq2372 (@Cash.Proof.aj ℝ _ _ _)
                                        have qq2374 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1865 qq2315 qq2373
                                        have qq2375 := @Cash.Proof.cLeaf ℝ qq6 qq564 (⟨1599968000, 0, 0⟩) (⟨0, 1599968000, 0⟩) rfl
                                        have qq2376 := @Cash.Proof.cLeaf ℝ qq6 qq578 (⟨99998, 0, 4⟩) (⟨0, 99998, 4⟩) rfl
                                        have qq2377 := @Cash.Proof.both ℝ _ qq570 qq584 qq2242 qq1771 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2375 qq2376 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2378 := @Cash.Proof.cLeaf ℝ qq6 qq592 (⟨51198976, 0, 4⟩) (⟨0, 51198976, 4⟩) rfl
                                        have qq2379 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq570 qq584) qq598 qq2330 qq1791 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2377 qq2378 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2380 := @Cash.Proof.cLeaf ℝ qq6 qq611 (⟨51198976000, 0, 0⟩) (⟨0, 51198976000, 0⟩) rfl
                                        have qq2381 := @Cash.Proof.cLeaf ℝ qq6 qq679 (⟨25599488, 0, 4⟩) (⟨0, 25599488, 4⟩) rfl
                                        have qq2382 := @Cash.Proof.both ℝ _ qq629 qq694 qq1880 qq1674 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2380 qq2381 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2383 := @Cash.Proof.cLeaf ℝ qq6 qq844 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
                                        have qq2384 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq629 qq694) qq850 qq2332 qq2113 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2382 qq2383 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2385 := Cash.Proof.both _ _ _ _ _ _ _ qq2379 qq2384 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2386 := @Cash.Proof.cLeaf ℝ qq6 qq978 (⟨102397952000, 0, 0⟩) (⟨0, 102397952000, 0⟩) rfl
                                        have qq2387 := @Cash.Proof.cLeaf ℝ qq6 qq229 (⟨129597408000, 0, 0⟩) (⟨0, 129597408000, 0⟩) rfl
                                        have qq2388 := Cash.Proof.both _ _ _ _ _ _ _ qq2386 qq2387 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2389 := @Cash.Proof.cLeaf ℝ qq6 qq1033 (⟨3999920000000, 0, 0⟩) (⟨0, 3999920000000, 0⟩) rfl
                                        have qq2390 := Cash.Proof.left1 _ _ _ _ _ qq2389 (@Cash.Proof.azr ℝ qq6 qq11)
                                        have qq2391 := @Cash.Proof.both ℝ _ qq1516 qq1072 qq2319 qq1634 Cash.Proof.z qq11 qq11 qq2388 qq2390 (@Cash.Proof.azl ℝ qq6 qq11)
                                        have qq2392 := @Cash.Proof.cLeaf ℝ qq6 qq914 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
                                        have qq2393 := @Cash.Proof.cLeaf ℝ qq6 qq926 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                        have qq2394 := @Cash.Proof.both ℝ _ qq920 (Cash.Proof.leaf ⟨0, 1, 4⟩ qq926) qq2002 qq1962 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2392 qq2393 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2395 := Cash.Proof.both _ _ _ _ _ _ _ qq2394 qq2391 (@Cash.Proof.azl ℝ qq6 qq11)
                                        have qq2396 := @Cash.Proof.cLeaf ℝ qq6 qq431 (⟨49999, 0, 4⟩) (⟨0, 49999, 4⟩) rfl
                                        have qq2397 := Cash.Proof.both _ _ _ _ _ _ _ qq2395 qq2396 (@Cash.Proof.azr ℝ qq6 qq11)
                                        have qq2398 := @Cash.Proof.cLeaf ℝ qq6 qq1197 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
                                        have qq2399 := @Cash.Proof.cLeaf ℝ qq6 qq1245 (⟨2, 0, 4⟩) (⟨0, 2, 4⟩) rfl
                                        have qq2400 := @Cash.Proof.both ℝ _ qq1218 qq1264 qq1678 qq1558 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2398 qq2399 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2401 := @Cash.Proof.cLeaf ℝ qq6 qq327 (⟨10399792, 0, 0⟩) (⟨0, 10399792, 0⟩) rfl
                                        have qq2402 := @Cash.Proof.cLeaf ℝ qq6 qq1391 (⟨12799744, 0, 4⟩) (⟨0, 12799744, 4⟩) rfl
                                        have qq2403 := @Cash.Proof.left1 ℝ _ qq14 qq1413 qq2071 Cash.Proof.z qq14 qq2402 (@Cash.Proof.azr ℝ qq6 qq14)
                                        have qq2404 := @Cash.Proof.both ℝ _ qq1525 qq1426 qq1843 qq2071 Cash.Proof.z qq14 qq14 qq2401 qq2403 (@Cash.Proof.azl ℝ qq6 qq14)
                                        have qq2405 := @Cash.Proof.both ℝ _ (Cash.Proof.node qq1218 qq1264) (Cash.Proof.node qq1525 qq1426) qq1679 qq2325 Cash.Proof.z qq14 qq14 qq2400 qq2404 (@Cash.Proof.azl ℝ qq6 qq14)
                                        have qq2406 := Cash.Proof.both _ _ _ _ _ _ _ qq2397 qq2405 (@Cash.Proof.aj ℝ qq6 qq11 qq14)
                                        have qq2407 := Cash.Proof.both _ _ _ _ _ _ _ qq2385 qq2406 (@Cash.Proof.azl ℝ _ _)
                                        have qq2408 := @Cash.Proof.cLeaf ℝ qq6 qq443 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
                                        have qq2409 := @Cash.Proof.cLeaf ℝ qq6 qq1392 (⟨0, 12799744, 4⟩) (⟨12799744, 0, 4⟩) rfl
                                        have qq2410 := Cash.Proof.both _ _ _ _ _ _ _ qq2408 qq2409 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2411 := @Cash.Proof.cLeaf ℝ qq6 qq429 (⟨0, 49999, 4⟩) (⟨49999, 0, 4⟩) rfl
                                        have qq2412 := @Cash.Proof.cLeaf ℝ qq6 qq785 (⟨0, 51198976, 4⟩) (⟨51198976, 0, 4⟩) rfl
                                        have qq2413 := @Cash.Proof.both ℝ _ qq1187 qq793 qq1772 qq1794 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2411 qq2412 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2414 := @Cash.Proof.cLeaf ℝ qq6 qq613 (⟨0, 51198976000, 0⟩) (⟨51198976000, 0, 0⟩) rfl
                                        have qq2415 := @Cash.Proof.both ℝ _ qq1535 qq632 qq1825 qq1820 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2413 qq2414 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2416 := @Cash.Proof.cLeaf ℝ qq6 qq575 (⟨0, 199996, 4⟩) (⟨199996, 0, 4⟩) rfl
                                        have qq2417 := @Cash.Proof.cLeaf ℝ qq6 qq227 (⟨0, 999980000000, 0⟩) (⟨999980000000, 0, 0⟩) rfl
                                        have qq2418 := @Cash.Proof.both ℝ _ qq585 qq1020 qq1697 (Cash.Proof.leaf ⟨999980000000, 0, 0⟩ qq227) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2416 qq2417 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2419 := Cash.Proof.both _ _ _ _ _ _ _ qq2418 qq2415 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2420 := @Cash.Proof.both ℝ _ qq1446 qq1540 (Cash.Proof.node qq2343 qq1675) (Cash.Proof.node qq1747 (Cash.Proof.node qq1825 qq1820)) Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2410 qq2419
                                          (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2421 := @Cash.Proof.cLeaf ℝ qq6 qq1248 (⟨0, 1, 4⟩) (⟨1, 0, 4⟩) rfl
                                        have qq2422 := @Cash.Proof.cLeaf ℝ qq6 qq929 (⟨1, 0, 4⟩) (⟨0, 1, 4⟩) rfl
                                        have qq2423 := Cash.Proof.both _ _ _ _ _ _ _ qq2421 qq2422 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2424 := @Cash.Proof.cLeaf ℝ qq6 qq654 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
                                        have qq2425 := @Cash.Proof.cLeaf ℝ qq6 qq841 (⟨0, 2048, 0⟩) (⟨2048, 0, 0⟩) rfl
                                        have qq2426 := @Cash.Proof.both ℝ _ qq664 qq851 qq2023 qq2053 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2424 qq2425 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2427 := @Cash.Proof.cLeaf ℝ qq6 qq1153 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
                                        have qq2428 := @Cash.Proof.both ℝ _ qq881 qq1163 (Cash.Proof.node qq2023 qq2053) qq2111 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2426 qq2427 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2429 := Cash.Proof.both _ _ _ _ _ _ _ qq2423 qq2428 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2430 := @Cash.Proof.cLeaf ℝ qq6 qq1093 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
                                        have qq2431 := @Cash.Proof.both ℝ _ qq1103 qq1379 qq2167 qq1383 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2430 qq1382 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2432 := @Cash.Proof.cLeaf ℝ qq6 qq828 (⟨0, 1599968000, 0⟩) (⟨1599968000, 0, 0⟩) rfl
                                        have qq2433 := @Cash.Proof.cLeaf ℝ qq6 qq772 (⟨0, 12799744000, 0⟩) (⟨12799744000, 0, 0⟩) rfl
                                        have qq2434 := @Cash.Proof.both ℝ _ qq838 qq782 qq2245 qq2264 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2432 qq2433 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2435 := @Cash.Proof.both ℝ _ qq1486 qq860 (Cash.Proof.node qq2167 qq1383) qq2271 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq2431 qq2434 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2436 := Cash.Proof.both _ _ _ _ _ _ _ qq2429 qq2435 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2437 := Cash.Proof.both _ _ _ _ _ _ _ qq2420 qq2436 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
                                        have qq2438 := Cash.Proof.both _ _ _ _ _ _ _ qq2407 qq2437 (@Cash.Proof.azr ℝ _ _)
                                        have qq2441 := fun (qq1 : (¬qq3 ^ 5 ≤ Inv.Scale.dust qq4 :)) => have qq956 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ qq952 qq954 qq955)
                                          (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq967 := (fun (qq924 : Cash.L.D (Cash.Proof.node qq927 qq930) 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq931 qq957 qq959 qq962 _ _ 1 6
                                          (@Cash.L.topD ℝ qq6 qq928) (Cash.L.refute _ _ qq943) (Cash.L.packD _ _ qq956) (Cash.L.negD _ _ _ qq965 qq924) (@Eq.refl Bool true) :); have qq968 := (Cash.L.negD _ _ _ qq965
                                          (Cash.L.refute _ _ qq967) :); have qq969 := (@Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq926) qq961) Cash.Proof.Kind.gt qq968 :);
                                          have qq973 := (Cash.Proof.hmul _ _ _ _ _ qq969 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 4⟩) rfl) qq972 :); have qq974 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq923 qq973
                                          (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ qq920 qq921 _ _ _ (@Cash.Proof.aj ℝ _ qq920 _) (@Cash.Proof.aj ℝ _ _ qq921)) (@Cash.Proof.aj ℝ _ _ _)) :);
                                          have qq1092 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq974 qq1081 qq1091 :);
                                          have qq1195 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1092 qq1168 qq1194 :);
                                          have qq1491 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1195 qq1451 qq1490 :);
                                          have qq1550 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq910 qq1491 qq1549 :);
                                          have qq2439 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1550 qq2374 qq2438 :); have qq2440 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq544 qq2439
                                          (@Cash.Proof.both ℝ _ _ qq543 qq11 qq14 _ _ _ (@Cash.Proof.cLeaf ℝ _ qq10 _ _ (@Eq.refl Bool true)) qq1377 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2440 :)
                                        exact Classical.byContradiction qq2441))) (abs_nonneg _))
  issue_leak s x τ := (q.issue_fee s x 0 (-1) τ).mono (by simp; exact le_rfl)
  absorb := q.absorb h
  cash l good len _ _ _ _ g := q.pay_lot m h l good len ⟨_,_,g⟩

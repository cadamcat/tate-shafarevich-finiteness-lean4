-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Gate.Move.Pass

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

namespace Theater
open Gems Apex

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open ANG hiding tap
open Wind hiding Chart
open scoped Classical
open Housing

variable (t : Theater) (r : Shard)

abbrev Spark := r.label → t.stock.Y → Dig
def pump : Station t.C (t.Spark r) :=
  Apex.Drum.fuel (t.space r) (t.fire 0) _

/-- Seat providing gate fuel. One bit for each fuel label on
each shard; thus shared across rows and lanes. -/
abbrev Mic := (t.lab r).Seat (t.pump r)

lemma pump_height : (t.lab r).ht (t.pump r) = 0 := by
  have e : (t.pump r).ready.ht = 0 := (Apex.Drum.fuel_open (t.space r) (t.fire 0) r.label).height
  rw [LEX.Env.ht,e,zero_div]

variable {r} (w : t.Mic r)

abbrev mic (i : t.RowLabel r) (y : t.stock.Y) : t.Ω r → Dig :=
  fun u => w.sym u i.1 y

lemma mic_typed (i y) : Typed (t.burner y) (t.mic w i y) :=
  Apex.Drum.fuel_typed (A := t.fire 0) w i.1 y

abbrev Note (r : Shard) := t.Ω r → (t.S r).Label

abbrev hall (i : t.RowLabel r) (z) := t.site i.2 (t.stock.color z)

/-- Send a register through one gate. -/
def wave (a : t.stock.Table) (f : t.Note r) : t.Note r :=
  fun u => (t.see _).symm fun (i,(z,k)) =>
    (∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y)) u

lemma wave_note (a) (f : t.Note r) (i z k) :
    t.ear _ (i,z,k) (t.wave w a f) =
      ∑ᶠ y, ∑ᶠ x, a z x y • beam (t.hall i z) (t.ear _ (i,x,k) f) (t.mic w i y) := by
  funext; unfold ear wave; rw [AddEquiv.apply_symm_apply]

variable {t} {a : t.stock.Table} {f g : t.Note r}

lemma Tune.wave (h : t.Tune _ f) : t.Tune _ (t.wave w a f) := by
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine typed_fin fun y => typed_fin fun x => ?_
  exact (beam.typed _ (h.color _) (t.mic_typed w _ _).color).map (a z x y • ·)

lemma wave_live (h : t.Tune _ f) {τ : (t.lab r).Trace} {G : Exact (t.Ω r)}
    (l : τ.Live G f) (m : τ.Live G w.sym) :
    τ.Live G (t.wave w a f) := by
  refine ear_live ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine live_fin fun y => live_fin fun x => ?_
  exact (beam.live _ (h.color _) (t.mic_typed w _ _).color
    (live_ear l _) (m.map fun q => q i.1 y)).map (a z x y • ·)

lemma wave_perm (π : (t.lab r).Perm) :
    t.wave (w.perm π) a (f ∘ π.act) = t.wave w a f ∘ π.act := by
  let := Fintype.ofFinite t.stock.slot
  let := Fintype.ofFinite t.stock.Y
  funext u
  unfold wave
  rw [Function.comp_apply]
  congr 1
  apply funext
  rintro ⟨i,z,k⟩
  simp only [finsum_eq_sum_of_fintype,Finset.sum_apply,Pi.smul_apply]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (a z x y • ·) (congrFun (proj_perm (t.hall i z)
    (t.ear _ (i,x,k) f * lamp t.k (t.mic w i y)) π).symm u)

set_option maxHeartbeats 4000000 in
lemma wave_thrust (h : t.Tune _ f) (ha : Gate t.stock a)
    {d e c : ℝ} (eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q)
    {R : Realm (t.space r)} (l : R.Held f d) (m : R.Held w.sym e) :
    R.Held (t.wave w a f) c := by
  refine ear_held ?_
  rintro ⟨i,z,k⟩
  rw [wave_note]
  refine holds_fin fun y => holds_fin fun x => ?_
  by_cases hx : a z x y = 0
  · rw [hx,zero_smul]; exact .zero
  refine (beam.holds _ (h _) (t.mic_typed w _ _) (held_ear l _) (m.map fun z => z i.1 y) ?_).map (a z x y • ·)
  intro p hp q hq hz u
  have r := (ha.range t.valid t.fits (t.offset_le _) hx hp hq hz u).2
  have j := eq _ ⟨Sector.nonneg hq, le_trans r <| mul_le_mul_of_nonneg_right
    (by (set_option backward.isDefEq.respectTransparency false in
         let qq2 := t.toDial
         let qq3 := qq2.s
         have qq4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let qq6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
         let qq7 := qq2.I
         let qq8 := Inv.Scale.H qq7
         let qq9 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 10000 Cash.Proof.eps)
         let qq10 := Cash.Proof.pre (Cash.L.Lg qq9) 1 Cash.Proof.eps
         let qq11 := Cash.Proof.pre (Real.log qq3⁻¹) 1 Cash.Proof.eps
         let qq14 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 5000 Cash.Proof.eps)
         let qq16 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 2500 Cash.Proof.eps)
         let qq18 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 1250 Cash.Proof.eps)
         let qq20 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 625 Cash.Proof.eps)
         let qq22 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 624 Cash.Proof.eps)
         let qq24 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 312 Cash.Proof.eps)
         let qq26 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 156 Cash.Proof.eps)
         let qq28 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 78 Cash.Proof.eps)
         let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 39 Cash.Proof.eps)
         let qq32 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 38 Cash.Proof.eps)
         let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 19 Cash.Proof.eps)
         let qq36 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 18 Cash.Proof.eps)
         let qq38 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 9 Cash.Proof.eps)
         let qq40 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 8 Cash.Proof.eps)
         let qq42 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 4 Cash.Proof.eps)
         let qq44 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 2 Cash.Proof.eps)
         let qq46 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq8 1 Cash.Proof.eps)
         let qq48 : ℝ := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps)
         let qq50 : ℝ := Nat.cast qq2.N
         let qq51 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 10000 Cash.Proof.eps)
         let qq53 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 5000 Cash.Proof.eps)
         let qq55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 2500 Cash.Proof.eps)
         let qq58 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 625 Cash.Proof.eps)
         let qq60 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 624 Cash.Proof.eps)
         let qq62 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 312 Cash.Proof.eps)
         let qq64 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 156 Cash.Proof.eps)
         let qq66 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 78 Cash.Proof.eps)
         let qq68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 39 Cash.Proof.eps)
         let qq70 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 38 Cash.Proof.eps)
         let qq72 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 19 Cash.Proof.eps)
         let qq74 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 18 Cash.Proof.eps)
         let qq76 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 9 Cash.Proof.eps)
         let qq78 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 8 Cash.Proof.eps)
         let qq80 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 4 Cash.Proof.eps)
         let qq82 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 2 Cash.Proof.eps)
         let qq84 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1 Cash.Proof.eps)
         let qq86 : ℝ := Nat.cast qq7.G
         let qq87 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 10000 Cash.Proof.eps)
         let qq89 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 5000 Cash.Proof.eps)
         let qq91 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 2500 Cash.Proof.eps)
         let qq93 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 1250 Cash.Proof.eps)
         let qq95 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 625 Cash.Proof.eps)
         let qq97 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 624 Cash.Proof.eps)
         let qq99 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 312 Cash.Proof.eps)
         let qq101 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 156 Cash.Proof.eps)
         let qq103 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 78 Cash.Proof.eps)
         let qq105 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 39 Cash.Proof.eps)
         let qq107 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 38 Cash.Proof.eps)
         let qq109 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 19 Cash.Proof.eps)
         let qq111 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 18 Cash.Proof.eps)
         let qq113 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 9 Cash.Proof.eps)
         let qq115 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 8 Cash.Proof.eps)
         let qq117 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 4 Cash.Proof.eps)
         let qq119 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 2 Cash.Proof.eps)
         let qq121 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq86 1 Cash.Proof.eps)
         have qq122 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq121
         let qq124 := qq7.L
         let qq125 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 32 Cash.Proof.eps)
         let qq127 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 16 Cash.Proof.eps)
         let qq131 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 2 Cash.Proof.eps)
         let qq133 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 1 Cash.Proof.eps)
         have qq134 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq133
         have qq135 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
         have qq136 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq137 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
         have qq138 := Cash.L.assemble _ _ _ _ _ _ (@Cash.L.assemble ℝ _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ _ _ _) (@Cash.L.linkAtom ℝ _ _ _) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.hpos ℝ _ _ rfl) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
           (@Cash.Proof.epsL ℝ _ _) rfl) (@Cash.Proof.aLeaf ℝ _ _ _ _ _ rfl)) qq135 (@Cash.Proof.hpos ℝ qq6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) qq136 qq137
         have qq139 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq140 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
         have qq141 := Cash.L.assemble _ _ _ _ _ _ qq138 qq138 (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨8, 0, 0⟩) rfl) qq139 qq140
         have qq142 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
         have qq143 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq144 := Cash.L.assemble _ _ _ _ _ _ qq141 qq142 (@Cash.Proof.hpos ℝ qq6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq143 (@Cash.Proof.ajs ℝ _ _ _)
         have qq145 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
         have qq146 := Cash.Proof.left0 _ _ _ _ _ qq145 (@Cash.Proof.azl ℝ qq6 qq133)
         have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq148 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 0⟩) rfl)
         have qq149 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) qq147 qq148
         have qq150 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
         have qq151 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 1000000) qq150
         have qq152 := @Cash.Proof.ajs ℝ qq6 qq133 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
         have qq153 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq124) qq151 qq152
         have qq154 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq153 (And.left (Dial.pay qq2))
         have qq155 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq124 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq156 := Cash.Proof.both _ _ _ _ _ _ _ qq145 qq155 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq157 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq158 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre qq124 1 Cash.Proof.eps)
         have qq159 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) qq158 (@Eq.refl Bool true)
         have qq160 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ (Cash.Proof.pre qq124 1 Cash.Proof.eps))
         have qq161 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq157 qq159 qq160) (Cash.L.negD _ _ 5 qq156 (Cash.L.packD _ _ qq154))
         have qq162 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq163 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq124 1 Cash.Proof.eps) (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
         have qq164 := Cash.Proof.both _ _ _ _ _ _ _ qq162 qq163 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq165 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq166 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) qq133
         have qq167 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) qq158 rfl
         have qq168 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ qq6 (⟨1000000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq165 qq167 qq166) (Cash.L.negD _ _ _ qq164 qq161)
         have qq169 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq170 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
         let qq171 := Cash.Proof.pre (Cash.L.Lg qq133) 1 Cash.Proof.eps
         have qq172 := @Cash.Proof.cLeaf ℝ qq6 qq171 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq173 := Cash.Proof.both _ _ _ _ _ _ _ qq170 qq172 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq174 := Cash.Proof.both _ _ _ _ _ _ _ qq169 qq173 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq175 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq171)))
         have qq177 := fun (qq132 : Cash.L.D qq133 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq134 qq144 qq146 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.left0 ℝ _ _ _ _ _ _
           (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azl ℝ _ _)) _ _ _ 7 qq132 qq149 qq168 (Cash.L.negD _ _ _ qq174 qq175) rfl
         have qq179 := fun (qq130 : Cash.L.D qq131 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq124 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq177)
           (Cash.L.refute _ _ qq177) qq130 rfl
         have qq181 := fun (qq129 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq124 _ _ _ 2 2
           (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq179) (Cash.L.refute _ _ qq179) qq129 rfl
         have qq183 := fun (qq128 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq124 _ _ _ 4 4
           (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq181) (Cash.L.refute _ _ qq181) qq128 rfl
         have qq185 := fun (qq126 : Cash.L.D qq127 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq124 _ _ _ 8 8 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq183)
           (Cash.L.refute _ _ qq183) qq126 rfl
         have qq187 := fun (qq123 : Cash.L.D qq125 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq124 _ _ _ 16 16 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq185)
           (Cash.L.refute _ _ qq185) qq123 rfl
         have qq188 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq124)
         have qq189 := Cash.Proof.preB qq124 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq190 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq189 rfl
         have qq191 := Cash.Proof.preB qq124 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq191 rfl
         have qq193 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq188 qq190) qq192
         have qq194 := Cash.Proof.preB qq124 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq195 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq194 rfl
         have qq196 := Cash.Proof.preB qq124 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq197 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq196 rfl
         have qq198 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq193 qq195) qq197
         have qq199 := Cash.Proof.preB qq124 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq200 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq199 rfl
         have qq201 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq124 32 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq202 := Cash.Proof.normNeg _ _ _ (Cash.Proof.powDouble _ _ _ _ qq198 qq200) qq201
         have qq203 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq86) qq202 (@Cash.Proof.ajs ℝ _ qq121 _)
         have qq204 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq203 (And.left (And.right (Dial.pay qq2)))
         have qq205 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq124 32 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq206 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq86 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq207 := Cash.Proof.both _ _ _ _ _ _ _ qq205 qq206 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq208 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq86 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq209 := Cash.Proof.both _ _ _ _ _ _ _ qq201 qq208 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq210 := Cash.L.negD _ _ 6 qq209 (Cash.L.negD _ _ 5 qq207 (Cash.L.packD _ _ qq204))
         have qq211 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq125
         have qq212 := Cash.Proof.left0 _ _ _ _ _ qq205 (@Cash.Proof.azl ℝ qq6 qq121)
         let qq213 := Cash.Proof.pre (Cash.L.Lg qq125) 1 Cash.Proof.eps
         have qq214 := @Cash.Proof.cLeaf ℝ qq6 qq213 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let qq215 := Cash.Proof.pre (Cash.L.Lg qq121) 1 Cash.Proof.eps
         let qq216 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq215
         have qq217 := Cash.Proof.left0 _ _ _ _ _ qq214 (@Cash.Proof.azl ℝ qq6 qq216)
         have qq218 := @Cash.Proof.cLeaf ℝ qq6 qq213 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq219 := @Cash.Proof.cLeaf ℝ qq6 qq215 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq220 := Cash.Proof.both _ _ _ _ _ _ _ qq218 qq219 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         let qq221 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq215
         have qq222 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq213) qq221)
         have qq224 := fun (qq120 : Cash.L.D qq121 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq122 qq211 qq212 qq217 _ _ 5 7 qq120 (Cash.L.refute _ _ qq187) qq210 (Cash.L.negD _ _ _ qq220 qq222) (@Eq.refl Bool true)
         have qq226 := fun (qq118 : Cash.L.D qq119 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq224)
           (Cash.L.refute _ _ qq224) qq118 rfl
         have qq228 := fun (qq116 : Cash.L.D qq117 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq226)
           (Cash.L.refute _ _ qq226) qq116 rfl
         have qq230 := fun (qq114 : Cash.L.D qq115 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq228)
           (Cash.L.refute _ _ qq228) qq114 rfl
         have qq232 := fun (qq112 : Cash.L.D qq113 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq230)
           (Cash.L.refute _ _ qq224) qq112 rfl
         have qq234 := fun (qq110 : Cash.L.D qq111 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq232)
           (Cash.L.refute _ _ qq232) qq110 rfl
         have qq236 := fun (qq108 : Cash.L.D qq109 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq234)
           (Cash.L.refute _ _ qq224) qq108 rfl
         have qq238 := fun (qq106 : Cash.L.D qq107 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq236)
           (Cash.L.refute _ _ qq236) qq106 rfl
         have qq240 := fun (qq104 : Cash.L.D qq105 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq238)
           (Cash.L.refute _ _ qq224) qq104 rfl
         have qq242 := fun (qq102 : Cash.L.D qq103 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq240)
           (Cash.L.refute _ _ qq240) qq102 rfl
         have qq244 := fun (qq100 : Cash.L.D qq101 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq242)
           (Cash.L.refute _ _ qq242) qq100 rfl
         have qq246 := fun (qq98 : Cash.L.D qq99 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq244)
           (Cash.L.refute _ _ qq244) qq98 rfl
         have qq248 := fun (qq96 : Cash.L.D qq97 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq246)
           (Cash.L.refute _ _ qq246) qq96 rfl
         have qq250 := fun (qq94 : Cash.L.D qq95 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq248)
           (Cash.L.refute _ _ qq224) qq94 rfl
         have qq252 := fun (qq92 : Cash.L.D qq93 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq250)
           (Cash.L.refute _ _ qq250) qq92 rfl
         have qq254 := fun (qq90 : Cash.L.D qq91 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq252)
           (Cash.L.refute _ _ qq252) qq90 rfl
         have qq256 := fun (qq88 : Cash.L.D qq89 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq254)
           (Cash.L.refute _ _ qq254) qq88 rfl
         have qq258 := fun (qq85 : Cash.L.D qq87 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq86 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq256)
           (Cash.L.refute _ _ qq256) qq85 rfl
         have qq259 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq86)
         have qq260 := Cash.Proof.preB qq86 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq261 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq260 rfl
         have qq262 := Cash.Proof.preB qq86 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq263 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq262 rfl
         have qq264 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq259 qq261) qq263
         have qq265 := Cash.Proof.preB qq86 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq266 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq265 rfl
         have qq267 := Cash.Proof.preB qq86 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq268 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq267 rfl
         have qq269 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq264 qq266) (@Cash.Proof.normAtom ℝ qq6 qq86) qq268
         have qq270 := Cash.Proof.preB qq86 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq271 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq270 rfl
         have qq272 := Cash.Proof.preB qq86 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq272 rfl
         have qq274 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq269 qq271) (@Cash.Proof.normAtom ℝ qq6 qq86) qq273
         have qq275 := Cash.Proof.preB qq86 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq276 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq275 rfl
         have qq277 := Cash.Proof.preB qq86 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq278 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq277 rfl
         have qq279 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq274 qq276) (@Cash.Proof.normAtom ℝ qq6 qq86) qq278
         have qq280 := Cash.Proof.preB qq86 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq281 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq280 rfl
         have qq282 := Cash.Proof.preB qq86 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq283 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq282 rfl
         have qq284 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq279 qq281) qq283
         have qq285 := Cash.Proof.preB qq86 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq286 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq285 rfl
         have qq287 := Cash.Proof.preB qq86 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq288 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq287 rfl
         have qq289 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq284 qq286) qq288
         have qq290 := Cash.Proof.preB qq86 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq291 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq290 rfl
         have qq292 := Cash.Proof.powSucc _ _ _ _ _ qq289 (@Cash.Proof.normAtom ℝ qq6 qq86) qq291
         have qq293 := Cash.Proof.preB qq86 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq294 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq293 rfl
         have qq295 := Cash.Proof.preB qq86 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq296 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq295 rfl
         have qq297 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq292 qq294) qq296
         have qq298 := Cash.Proof.preB qq86 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq299 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq298 rfl
         have qq300 := Cash.Proof.preB qq86 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq301 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq300 rfl
         have qq302 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq297 qq299) qq301
         have qq303 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq86 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq304 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq50) (Cash.Proof.normNeg _ _ _ qq302 qq303) (@Cash.Proof.ajs ℝ _ qq84 _)
         have qq305 := And.left (And.right (And.right (And.right (Dial.pay qq2))))
         have qq306 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq304 qq305
         have qq307 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq86 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq308 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq50 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq309 := Cash.Proof.both _ _ _ _ _ _ _ qq307 qq308 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq310 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq50 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq311 := Cash.Proof.both _ _ _ _ _ _ _ qq303 qq310 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq312 := Cash.L.negD _ _ 6 qq311 (Cash.L.negD _ _ 5 qq309 (Cash.L.packD _ _ qq306))
         have qq313 := Cash.Proof.left0 _ _ _ _ _ qq307 (@Cash.Proof.azl ℝ qq6 qq84)
         let qq314 := Cash.Proof.pre (Cash.L.Lg qq87) 1 Cash.Proof.eps
         have qq315 := @Cash.Proof.cLeaf ℝ qq6 qq314 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let qq316 := Cash.Proof.pre (Cash.L.Lg qq84) 1 Cash.Proof.eps
         let qq317 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq316
         have qq318 := Cash.Proof.left0 _ _ _ _ _ qq315 (@Cash.Proof.azl ℝ qq6 qq317)
         have qq319 := @Cash.Proof.cLeaf ℝ qq6 qq314 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq320 := @Cash.Proof.cLeaf ℝ qq6 qq316 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq321 := Cash.Proof.both _ _ _ _ _ _ _ qq319 qq320 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         let qq322 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq316
         have qq323 := @Cash.L.topD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq314) qq322)
         have qq325 := fun (qq83 : Cash.L.D qq84 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq87) qq313 qq318 _ _ 5 7 qq83
           (Cash.L.refute _ _ qq258) qq312 (Cash.L.negD _ _ _ qq321 qq323) (@Eq.refl Bool true)
         have qq327 := fun (qq81 : Cash.L.D qq82 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq325)
           (Cash.L.refute _ _ qq325) qq81 rfl
         have qq329 := fun (qq79 : Cash.L.D qq80 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq327)
           (Cash.L.refute _ _ qq327) qq79 rfl
         have qq331 := fun (qq77 : Cash.L.D qq78 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq329)
           (Cash.L.refute _ _ qq329) qq77 rfl
         have qq333 := fun (qq75 : Cash.L.D qq76 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq331)
           (Cash.L.refute _ _ qq325) qq75 rfl
         have qq335 := fun (qq73 : Cash.L.D qq74 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq333)
           (Cash.L.refute _ _ qq333) qq73 rfl
         have qq337 := fun (qq71 : Cash.L.D qq72 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq335)
           (Cash.L.refute _ _ qq325) qq71 rfl
         have qq339 := fun (qq69 : Cash.L.D qq70 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq337)
           (Cash.L.refute _ _ qq337) qq69 rfl
         have qq341 := fun (qq67 : Cash.L.D qq68 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq339)
           (Cash.L.refute _ _ qq325) qq67 rfl
         have qq343 := fun (qq65 : Cash.L.D qq66 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq341)
           (Cash.L.refute _ _ qq341) qq65 rfl
         have qq345 := fun (qq63 : Cash.L.D qq64 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq343)
           (Cash.L.refute _ _ qq343) qq63 rfl
         have qq347 := fun (qq61 : Cash.L.D qq62 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq345)
           (Cash.L.refute _ _ qq345) qq61 rfl
         have qq349 := fun (qq59 : Cash.L.D qq60 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq347)
           (Cash.L.refute _ _ qq347) qq59 rfl
         have qq351 := fun (qq57 : Cash.L.D qq58 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq349)
           (Cash.L.refute _ _ qq325) qq57 rfl
         have qq353 := fun (qq56 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 625 625
           (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq351) (Cash.L.refute _ _ qq351) qq56 rfl
         have qq355 := fun (qq54 : Cash.L.D qq55 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq353)
           (Cash.L.refute _ _ qq353) qq54 rfl
         have qq357 := fun (qq52 : Cash.L.D qq53 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq355)
           (Cash.L.refute _ _ qq355) qq52 rfl
         have qq359 := fun (qq49 : Cash.L.D qq51 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq50 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq357)
           (Cash.L.refute _ _ qq357) qq49 rfl
         have qq360 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq50)
         have qq361 := Cash.Proof.preB qq50 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq362 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq361 rfl
         have qq363 := Cash.Proof.preB qq50 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq364 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq363 rfl
         have qq365 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq360 qq362) qq364
         have qq366 := Cash.Proof.preB qq50 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq367 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq366 rfl
         have qq368 := Cash.Proof.preB qq50 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq369 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq368 rfl
         have qq370 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq365 qq367) (@Cash.Proof.normAtom ℝ qq6 qq50) qq369
         have qq371 := Cash.Proof.preB qq50 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq371 rfl
         have qq373 := Cash.Proof.preB qq50 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq374 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq373 rfl
         have qq375 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq370 qq372) (@Cash.Proof.normAtom ℝ qq6 qq50) qq374
         have qq376 := Cash.Proof.preB qq50 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq376 rfl
         have qq378 := Cash.Proof.preB qq50 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq379 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq378 rfl
         have qq380 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq375 qq377) (@Cash.Proof.normAtom ℝ qq6 qq50) qq379
         have qq381 := Cash.Proof.preB qq50 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq382 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq381 rfl
         have qq383 := Cash.Proof.preB qq50 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq383 rfl
         have qq385 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq380 qq382) qq384
         have qq386 := Cash.Proof.preB qq50 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq387 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq386 rfl
         have qq388 := Cash.Proof.preB qq50 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq388 rfl
         have qq390 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq385 qq387) qq389
         have qq391 := Cash.Proof.preB qq50 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq392 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq391 rfl
         have qq393 := Cash.Proof.powSucc _ _ _ _ _ qq390 (@Cash.Proof.normAtom ℝ qq6 qq50) qq392
         have qq394 := Cash.Proof.preB qq50 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq394 rfl
         have qq396 := Cash.Proof.preB qq50 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq397 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq396 rfl
         have qq398 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq393 qq395) qq397
         have qq399 := Cash.Proof.preB qq50 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq400 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq399 rfl
         have qq401 := Cash.Proof.preB qq50 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq402 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq401 rfl
         have qq403 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq398 qq400) qq402
         have qq404 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq50 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq405 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast qq2.n)) (Cash.Proof.normNeg _ _ _ qq403 qq404) (@Cash.Proof.ajs ℝ _ qq48 _)
         have qq406 := And.right (And.right (And.right (And.right (Dial.pay qq2))))
         have qq407 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq405 (And.left qq406)
         have qq408 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq50 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq409 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq410 := Cash.Proof.both _ _ _ _ _ _ _ qq408 qq409 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq411 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Nat.cast qq2.n) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq412 := Cash.Proof.both _ _ _ _ _ _ _ qq404 qq411 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq413 := Cash.L.negD _ _ 6 qq412 (Cash.L.negD _ _ 5 qq410 (Cash.L.packD _ _ qq407))
         have qq414 := Cash.Proof.left0 _ _ _ _ _ qq408 (@Cash.Proof.azl ℝ qq6 qq48)
         have qq415 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let qq416 := Cash.Proof.pre (Cash.L.Lg qq48) 1 Cash.Proof.eps
         let qq417 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq416
         have qq418 := Cash.Proof.left1 _ _ _ _ _ qq415 (@Cash.Proof.azr ℝ qq6 qq417)
         let qq419 := Cash.Proof.node qq417 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps))
         have qq421 := fun (qq47 : Cash.L.D qq48 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq48) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq51) qq414 qq418 _ _ 5 _ qq47
           (Cash.L.refute _ _ qq359) qq413 (@Cash.L.topD ℝ qq6 qq419) (@Eq.refl Bool true)
         have qq422 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ qq8 _ qq46 _ _ (@Cash.Proof.normAtom ℝ _ qq8) (@Cash.Proof.normNeg ℝ _ _ qq48 _ (@Cash.Proof.normAtom ℝ qq6 (Nat.cast qq2.n)) qq409)
           (@Cash.Proof.ajs ℝ _ qq46 _)) (And.left (And.right qq406))
         have qq423 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq8 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq424 := Cash.Proof.both _ _ _ _ _ _ _ qq411 qq423 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq425 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq8 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq426 := Cash.Proof.both _ _ _ _ _ _ _ qq409 qq425 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq427 := Cash.L.negD _ _ 6 qq426 (Cash.L.negD _ _ 5 qq424 (Cash.L.packD _ _ qq422))
         have qq428 := Cash.Proof.left0 _ _ _ _ _ qq411 (@Cash.Proof.azl ℝ qq6 qq46)
         have qq429 := @Cash.Proof.cLeaf ℝ qq6 qq416 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         let qq430 := Cash.Proof.pre (Cash.L.Lg qq46) 1 Cash.Proof.eps
         let qq431 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq430
         have qq432 := Cash.Proof.left0 _ _ _ _ _ qq429 (@Cash.Proof.azl ℝ qq6 qq431)
         have qq433 := @Cash.Proof.cLeaf ℝ qq6 qq416 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq434 := @Cash.Proof.cLeaf ℝ qq6 qq430 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq435 := Cash.Proof.both _ _ _ _ _ _ _ qq433 qq434 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         let qq436 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq430
         have qq437 := Cash.L.negD _ _ _ qq435 (@Cash.L.topD ℝ qq6 (Cash.Proof.node qq417 qq436))
         have qq439 := fun (qq45 : Cash.L.D qq46 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq48) qq428 qq432 _ _ 5 7 qq45
           (Cash.L.refute _ _ qq421) qq427 qq437 (@Eq.refl Bool true)
         have qq441 := fun (qq43 : Cash.L.D qq44 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq439)
           (Cash.L.refute _ _ qq439) qq43 rfl
         have qq443 := fun (qq41 : Cash.L.D qq42 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq441)
           (Cash.L.refute _ _ qq441) qq41 rfl
         have qq445 := fun (qq39 : Cash.L.D qq40 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq443)
           (Cash.L.refute _ _ qq443) qq39 rfl
         have qq447 := fun (qq37 : Cash.L.D qq38 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 8 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq445)
           (Cash.L.refute _ _ qq439) qq37 rfl
         have qq449 := fun (qq35 : Cash.L.D qq36 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq447)
           (Cash.L.refute _ _ qq447) qq35 rfl
         have qq451 := fun (qq33 : Cash.L.D qq34 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq449)
           (Cash.L.refute _ _ qq439) qq33 rfl
         have qq453 := fun (qq31 : Cash.L.D qq32 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq451)
           (Cash.L.refute _ _ qq451) qq31 rfl
         have qq455 := fun (qq29 : Cash.L.D qq30 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq453)
           (Cash.L.refute _ _ qq439) qq29 rfl
         have qq457 := fun (qq27 : Cash.L.D qq28 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq455)
           (Cash.L.refute _ _ qq455) qq27 rfl
         have qq459 := fun (qq25 : Cash.L.D qq26 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq457)
           (Cash.L.refute _ _ qq457) qq25 rfl
         have qq461 := fun (qq23 : Cash.L.D qq24 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 156 156 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq459)
           (Cash.L.refute _ _ qq459) qq23 rfl
         have qq463 := fun (qq21 : Cash.L.D qq22 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq461)
           (Cash.L.refute _ _ qq461) qq21 rfl
         have qq465 := fun (qq19 : Cash.L.D qq20 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq463)
           (Cash.L.refute _ _ qq439) qq19 rfl
         have qq467 := fun (qq17 : Cash.L.D qq18 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq465)
           (Cash.L.refute _ _ qq465) qq17 rfl
         have qq469 := fun (qq15 : Cash.L.D qq16 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq467)
           (Cash.L.refute _ _ qq467) qq15 rfl
         have qq471 := fun (qq13 : Cash.L.D qq14 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq469)
           (Cash.L.refute _ _ qq469) qq13 rfl
         have qq473 := fun (qq12 : Cash.L.D qq9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ qq8 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ qq471)
           (Cash.L.refute _ _ qq471) qq12 rfl
         have qq474 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq8)
         have qq475 := Cash.Proof.preB qq8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq476 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq475 rfl
         have qq477 := Cash.Proof.preB qq8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq478 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq477 rfl
         have qq479 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq474 qq476) qq478
         have qq480 := Cash.Proof.preB qq8 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq480 rfl
         have qq482 := Cash.Proof.preB qq8 _ _ _ 8 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq483 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq482 rfl
         have qq484 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq479 qq481) (@Cash.Proof.normAtom ℝ qq6 qq8) qq483
         have qq485 := Cash.Proof.preB qq8 _ _ _ 9 9 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq485 rfl
         have qq487 := Cash.Proof.preB qq8 _ _ _ 18 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq487 rfl
         have qq489 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq484 qq486) (@Cash.Proof.normAtom ℝ qq6 qq8) qq488
         have qq490 := Cash.Proof.preB qq8 _ _ _ 19 19 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq491 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq490 rfl
         have qq492 := Cash.Proof.preB qq8 _ _ _ 38 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq492 rfl
         have qq494 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq489 qq491) (@Cash.Proof.normAtom ℝ qq6 qq8) qq493
         have qq495 := Cash.Proof.preB qq8 _ _ _ 39 39 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq496 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq495 rfl
         have qq497 := Cash.Proof.preB qq8 _ _ _ 78 78 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq498 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq497 rfl
         have qq499 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq494 qq496) qq498
         have qq500 := Cash.Proof.preB qq8 _ _ _ 156 156 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq501 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq500 rfl
         have qq502 := Cash.Proof.preB qq8 _ _ _ 312 312 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq503 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq502 rfl
         have qq504 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq499 qq501) qq503
         have qq505 := Cash.Proof.preB qq8 _ _ _ 624 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq506 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq505 rfl
         have qq507 := Cash.Proof.powSucc _ _ _ _ _ qq504 (@Cash.Proof.normAtom ℝ qq6 qq8) qq506
         have qq508 := Cash.Proof.preB qq8 _ _ _ 625 625 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq508 rfl
         have qq510 := Cash.Proof.preB qq8 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq511 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq510 rfl
         have qq512 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq507 qq509) qq511
         have qq513 := Cash.Proof.preB qq8 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq514 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq513 rfl
         have qq515 := Cash.Proof.preB qq8 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq515 rfl
         have qq517 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq512 qq514) qq516
         have qq518 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq8 10000 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq519 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq6 (qq3⁻¹)) (Cash.Proof.normNeg _ _ _ qq517 qq518) (@Cash.Proof.ajs ℝ _ _ _)
         have qq520 := And.left (And.right (And.right (And.right qq406)))
         have qq521 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq519 qq520
         have qq522 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq8 10000 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq523 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq3⁻¹ 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq524 := Cash.Proof.both _ _ _ _ _ _ _ qq522 qq523 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq526 := fun (qq5 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq9)
           (@Cash.L.linkGiven ℝ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ qq9 _ _ _ qq9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ qq9)) (@Cash.Proof.left1 ℝ _ _ _ _ _ _
           (@Cash.Proof.cLeaf ℝ _ qq11 _ _ rfl) (@Cash.Proof.azr ℝ _ _)) _ _ 6 _ (Cash.L.refute _ _ qq473) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 qq524 (Cash.L.packD _ _ qq521)) qq5 rfl
         have qq527 := @Cash.Proof.cLeaf ℝ qq6 qq10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq528 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq529 := Cash.Proof.both _ _ _ _ _ _ _ qq527 qq528 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq530 := Cash.L.negD _ _ _ qq529 (Cash.L.refute _ _ qq526)
         let qq531 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq11
         have qq532 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq10) qq531) Cash.Proof.Kind.ge qq530
         have qq533 := @Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 69314718⟩) rfl
         have qq534 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq535 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
         have qq536 := Cash.L.log2Upper _ _ qq135 (Cash.Proof.left1 _ _ _ _ _ qq534 qq535)
         have qq537 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq538 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have qq539 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) qq538 rfl
         have qq540 := Cash.Proof.mulL _ _ _ _ _ _ qq537 qq539 (@Cash.Proof.aj ℝ _ _ _)
         have qq541 := Cash.L.posScaleD _ _ _ 1 qq533 qq540 (Cash.L.packD _ _ qq536)
         have qq542 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq541
         have qq543 := @Cash.Proof.hpos ℝ qq6 (⟨547206009595177582129920000, 0, 17856⟩) rfl
         have qq544 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨547206009595177582129920000, 0, 17856⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq545 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 789451385635968000000000000, 17856⟩) qq538 rfl
         have qq546 := Cash.Proof.mulL _ _ _ _ _ _ qq544 qq545 (@Cash.Proof.aj ℝ _ _ _)
         have qq547 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq548 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq549 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))
         have qq550 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq95) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq93) qq294 qq547 (Cash.Proof.left1 _ _ _ _ _ qq548 qq549)
         have qq551 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)
         have qq552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000000, 0, 0⟩) (⟨800000000, 0, 0⟩) qq551 (@Eq.refl Bool true)
         have qq553 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)
         have qq554 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨800000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) qq553 (@Eq.refl Bool true)
         have qq555 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))
         have qq556 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq550)) (Cash.Proof.mulL _ _ _ _ _ _ qq552 qq554 qq555)
         have qq557 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq542 qq543 qq546) qq556 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq560 := fun (qq558 : Cash.L.D qq419 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq48) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq51) qq414 qq418 _ _ 5 _
           (@Cash.L.topD ℝ qq6 qq48) (Cash.L.refute _ _ qq359) qq413 qq558 rfl
         have qq561 := @Cash.L.unpackD ℝ qq6 qq419 Cash.Proof.Kind.ge (Cash.L.refute _ _ qq560)
         have qq562 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq416) rfl
         have qq563 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)
         have qq564 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) qq563 (@Eq.refl Bool true)
         have qq565 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416) (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps))
         have qq566 := Cash.Proof.hmul _ _ _ _ _ qq561 (@Cash.Proof.hpos ℝ qq6 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq562 qq564 qq565)
         have qq567 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq557 qq566 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _))
         have qq568 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq569 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq570 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))
         have qq571 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq76) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq74) qq372 qq568 (Cash.Proof.left1 _ _ _ _ _ qq569 qq570)
         have qq572 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)
         have qq573 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) qq572 (@Eq.refl Bool true)
         have qq574 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)
         have qq575 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 10240000, 0⟩) qq574 (@Eq.refl Bool true)
         have qq576 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps))
         have qq577 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq571)) (Cash.Proof.mulL _ _ _ _ _ _ qq573 qq575 qq576)
         have qq578 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))
         have qq579 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps))
         have qq580 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))
         have qq581 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq578 qq579) qq580
         have qq582 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)))
         have qq583 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq567 qq577 (Cash.Proof.left0 _ _ _ _ _ qq581 qq582)
         let qq585 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)
         let qq586 := Cash.Proof.node qq585 (Cash.Proof.node qq221 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))
         have qq587 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq107
         have qq588 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq105
         have qq589 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) qq216
         have qq590 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq591 := Cash.Proof.both _ _ _ _ _ _ _ qq219 qq590 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq592 := Cash.Proof.left1 _ _ _ _ _ qq591 (@Cash.Proof.azr ℝ qq6 qq585)
         have qq593 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq587 qq122 qq588 qq278 qq589 qq592
         have qq594 := @Cash.L.weaken ℝ _ qq105 1 3 rfl (Cash.L.refute _ _ qq240)
         have qq595 := fun (qq584 : Cash.L.D qq586 3) => Cash.L.orClash _ _ _ _ qq593 qq594 qq584
         have qq596 := @Cash.L.unpackD ℝ qq6 qq586 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq595)
         have qq597 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)
         have qq598 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25600000000, 0, 0⟩) (⟨25600000000, 0, 0⟩) qq597 (@Eq.refl Bool true)
         have qq599 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq600 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)
         have qq601 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) qq600 (@Eq.refl Bool true)
         have qq602 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))
         have qq603 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))
         have qq604 := Cash.Proof.mulL _ _ _ _ _ _ qq598 (Cash.Proof.mulL _ _ _ _ _ _ qq599 qq601 qq602) qq603
         let qq606 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq607 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ qq6 qq3)
         have qq608 := Cash.Proof.preB qq3 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq609 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq608 rfl
         have qq610 := Cash.Proof.preB qq3 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq611 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq610 rfl
         have qq612 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq607 qq609) qq611
         have qq613 := Cash.Proof.preB qq3 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps)
         have qq614 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq613 rfl
         have qq615 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normOne ℝ qq6) (Cash.Proof.powDouble _ _ _ _ qq612 qq614) (@Cash.Proof.aj ℝ _ _ _)
         have qq616 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have qq617 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ qq6 2) qq616
         have qq618 := @Cash.Proof.aLeaf ℝ qq6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq619 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))
         have qq620 := Cash.Proof.normSub _ _ _ _ _ qq615 qq617 (Cash.Proof.left0 _ _ _ _ _ qq618 qq619)
         have qq622 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq623 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq3 8 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq624 := Cash.Proof.both _ _ _ _ _ _ _ qq622 qq623 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq625 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre qq3 8 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq626 := Cash.Proof.both _ _ _ _ _ _ _ qq162 qq625 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq628 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))
         have qq629 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))
         have qq630 := @Cash.L.topD ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))
         have qq634 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq635 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 7⟩) (⟨1, 0, 7⟩) qq634 (@Eq.refl Bool true)
         have qq638 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq639 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq640 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))
         have qq641 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq24) qq501 qq638 (Cash.Proof.left1 _ _ _ _ _ qq639 qq640)
         have qq642 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)
         have qq643 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32, 0, 0⟩) (⟨32, 0, 0⟩) qq642 (@Eq.refl Bool true)
         have qq644 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)
         have qq645 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨32, 0, 0⟩) (⟨0, 64, 0⟩) qq644 (@Eq.refl Bool true)
         have qq646 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq647 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq641)) (Cash.Proof.mulL _ _ _ _ _ _ qq643 qq645 qq646)
         let qq649 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))) qq322
         have qq650 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps)) qq317
         have qq651 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq652 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps))
         have qq653 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq651 qq652) qq320 qq652
         have qq654 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq78) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq76) qq369 qq650 qq653
         have qq655 := @Cash.L.weaken ℝ _ qq76 1 3 rfl (Cash.L.refute _ _ qq333)
         have qq656 := fun (qq648 : Cash.L.D qq649 3) => Cash.L.orClash _ _ _ _ qq654 qq655 qq648
         have qq657 := @Cash.L.unpackD ℝ qq6 qq649 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq656)
         have qq658 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq659 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) qq574 rfl
         have qq660 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps)
         have qq661 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) qq660 (@Eq.refl Bool true)
         have qq662 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))
         have qq663 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 10240000, 0⟩ qq316)
         have qq664 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq659 qq661 qq662) qq658 qq663
         let qq666 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)
         let qq667 := Cash.Proof.node (Cash.Proof.node qq666 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))) qq322
         have qq668 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) qq317
         have qq669 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq670 := Cash.Proof.left1 _ _ _ _ _ qq669 (@Cash.Proof.azr ℝ qq6 qq666)
         have qq671 := Cash.Proof.both _ _ _ _ _ _ _ qq670 qq320 (@Cash.Proof.azr ℝ qq6 qq666)
         have qq672 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq70) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq68) qq379 qq668 qq671
         have qq673 := @Cash.L.weaken ℝ _ qq68 1 3 rfl (Cash.L.refute _ _ qq341)
         have qq674 := fun (qq665 : Cash.L.D qq667 3) => Cash.L.orClash _ _ _ _ qq672 qq673 qq665
         have qq675 := @Cash.L.unpackD ℝ qq6 qq667 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq674)
         have qq676 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq677 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)
         have qq678 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) qq677 (@Eq.refl Bool true)
         have qq679 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)
         have qq680 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) qq679 (@Eq.refl Bool true)
         have qq681 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq682 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 2560000, 0⟩ qq316)
         have qq683 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq678 qq680 qq681) qq676 qq682
         have qq684 := @Cash.Proof.aLeaf ℝ qq6 qq316 (⟨0, 10240000, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 12800000, 0⟩) rfl
         have qq685 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq686 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))
         have qq687 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq688 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq685 qq686) qq687
         have qq689 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨0, 12800000, 0⟩ qq316)
         have qq690 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq657 qq664) (Cash.Proof.heqMul _ _ _ qq675 qq683) (Cash.Proof.both _ _ _ _ _ _ _ qq688 qq684 qq689)
         have qq691 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
         have qq692 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))
         have qq693 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq694 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq691 qq692) qq693
         have qq695 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316)
         have qq696 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 10240000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq78) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316)) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq697 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq694 qq695) qq696
         have qq698 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq647 qq690 qq697
         have qq699 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq700 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq701 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps))
         have qq702 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq78) qq367 qq699 (Cash.Proof.left1 _ _ _ _ _ qq700 qq701)
         have qq703 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) qq660 rfl
         have qq704 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)
         have qq705 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) qq704 (@Eq.refl Bool true)
         have qq706 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
         have qq707 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq702)) (Cash.Proof.mulL _ _ _ _ _ _ qq703 qq705 qq706)
         have qq708 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq78) 1 Cash.Proof.eps) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
         have qq709 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))
         have qq710 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq711 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq708 qq709) qq710
         have qq712 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
         have qq713 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)))
         have qq714 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq715 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq711 qq712 qq713) qq714
         have qq716 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq698 qq707 qq715
         have qq717 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))
         have qq718 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq719 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)))
         have qq720 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq717 qq718) qq719
         have qq721 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq722 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node
           (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq70) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))
         have qq724 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq725 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq726 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps))
         have qq727 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq99) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq97) qq288 qq724 (Cash.Proof.left1 _ _ _ _ _ qq725 qq726)
         have qq728 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)
         have qq729 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1600000000, 0, 0⟩) (⟨1600000000, 0, 0⟩) qq728 (@Eq.refl Bool true)
         have qq730 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)
         have qq731 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1600000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) qq730 (@Eq.refl Bool true)
         have qq732 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))
         have qq733 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq727)) (Cash.Proof.mulL _ _ _ _ _ _ qq729 qq731 qq732)
         have qq734 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq735 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq736 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps))
         have qq737 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq72) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq70) qq377 qq734 (Cash.Proof.left1 _ _ _ _ _ qq735 qq736)
         have qq738 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2560000, 0, 0⟩) (⟨2560000, 0, 0⟩) qq679 rfl
         have qq739 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps)
         have qq740 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2560000, 0, 0⟩) (⟨0, 5120000, 0⟩) qq739 (@Eq.refl Bool true)
         have qq741 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq742 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq737)) (Cash.Proof.mulL _ _ _ _ _ _ qq738 qq740 qq741)
         have qq743 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq127
         have qq744 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))
         have qq745 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq746 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq747 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))
         have qq748 := Cash.L.sqLinked _ _ _ _ _ _ qq744 qq743 qq197 qq745 (Cash.Proof.left1 _ _ _ _ _ qq746 qq747)
         have qq749 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)
         have qq750 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2000000000000, 0, 0⟩) (⟨2000000000000, 0, 0⟩) qq749 (@Eq.refl Bool true)
         have qq751 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq752 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2000000000000, 0, 0⟩) (⟨0, 4000000000000, 0⟩) qq751 (@Eq.refl Bool true)
         have qq753 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq754 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq748)) (Cash.Proof.mulL _ _ _ _ _ _ qq750 qq752 qq753)
         have qq755 := Cash.Proof.hadd _ _ _ _ _ qq742 qq754 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq756 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))
         have qq757 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq758 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq759 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq760 := Cash.L.sqLinked _ _ _ _ _ _ qq756 qq744 qq195 qq757 (Cash.Proof.left1 _ _ _ _ _ qq758 qq759)
         have qq761 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4000000000000, 0, 0⟩) (⟨4000000000000, 0, 0⟩) qq751 rfl
         have qq762 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq763 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4000000000000, 0, 0⟩) (⟨0, 8000000000000, 0⟩) qq762 (@Eq.refl Bool true)
         have qq764 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq765 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq760)) (Cash.Proof.mulL _ _ _ _ _ _ qq761 qq763 qq764)
         have qq766 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 4000000000000, 0⟩) (⟨4000000000000, 0, 0⟩) rfl
         have qq767 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)))
         have qq768 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq769 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq766 qq767) qq768
         have qq770 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 5120000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq771 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq755 qq765 (Cash.Proof.left0 _ _ _ _ _ qq769 qq770)
         have qq772 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq773 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq774 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))
         have qq775 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq89) qq299 qq772 (Cash.Proof.left1 _ _ _ _ _ qq773 qq774)
         have qq776 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)
         have qq777 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200000000, 0, 0⟩) (⟨200000000, 0, 0⟩) qq776 (@Eq.refl Bool true)
         have qq778 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)
         have qq779 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨200000000, 0, 0⟩) (⟨0, 400000000, 0⟩) qq778 (@Eq.refl Bool true)
         have qq780 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps))
         have qq781 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq775)) (Cash.Proof.mulL _ _ _ _ _ _ qq777 qq779 qq780)
         let qq783 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)
         let qq784 := Cash.Proof.pre (Cash.L.Lg qq40) 1 Cash.Proof.eps
         let qq785 := Cash.Proof.node qq783 (Cash.Proof.node qq436 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq784))
         have qq786 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq784) qq431
         have qq787 := @Cash.Proof.cLeaf ℝ qq6 qq784 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq788 := Cash.Proof.both _ _ _ _ _ _ _ qq434 qq787 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq789 := Cash.Proof.left1 _ _ _ _ _ qq788 (@Cash.Proof.azr ℝ qq6 qq783)
         have qq790 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq40) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq38) qq483 qq786 qq789
         have qq791 := @Cash.L.weaken ℝ _ qq38 1 3 rfl (Cash.L.refute _ _ qq447)
         have qq792 := fun (qq782 : Cash.L.D qq785 3) => Cash.L.orClash _ _ _ _ qq790 qq791 qq782
         have qq793 := @Cash.L.unpackD ℝ qq6 qq785 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq792)
         have qq794 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)
         have qq795 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) qq794 (@Eq.refl Bool true)
         have qq796 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq797 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq784) rfl
         have qq798 := Cash.Proof.mulL _ _ _ _ _ _ qq796 qq797 (@Cash.Proof.aj ℝ _ _ _)
         have qq799 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784))
         have qq800 := Cash.Proof.heqMul _ _ _ qq793 (Cash.Proof.mulL _ _ _ _ _ _ qq795 qq798 qq799)
         have qq801 := Cash.Proof.hadd _ _ _ _ _ qq781 qq800 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq802 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq771 qq801 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq803 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))
         have qq804 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq805 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps))
         have qq806 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
         have qq807 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq808 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq805 qq806) qq807
         have qq809 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))
         have qq810 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq803 qq804) qq808 qq809
         have qq811 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq733 qq802 qq810
         have qq812 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq70) 1 Cash.Proof.eps) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
         have qq813 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))
         have qq814 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))
         have qq815 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq812 qq813) qq814
         have qq816 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps))
           (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))
         have qq817 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨10240000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))))
         have qq818 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq815 qq816) qq817
         have qq819 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq820 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq821 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq822 := Cash.Proof.both _ _ _ _ _ _ _ qq818 (Cash.Proof.left1 _ _ _ _ _ qq819 qq820) qq821
         have qq823 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps)))
         have qq824 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))
         have qq825 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)
         have qq826 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
         have qq827 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq828 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq823 qq824) (Cash.Proof.right0 _ _ _ _ _ qq825 qq826) qq827
         have qq829 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node
           (Cash.Proof.leaf ⟨10240000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))
         have qq831 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq76) 1 Cash.Proof.eps) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
         have qq832 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq833 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq834 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq831 qq832) qq833
         have qq835 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
         have qq836 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))))
         have qq837 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq834 qq835) qq836
         have qq838 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))))
         have qq839 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20480000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq840 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))))))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq95) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))))
         have qq841 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq837 qq838) qq839 qq840
         have qq842 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215)
         have qq843 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)))
         have qq844 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 25600000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf
           ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))))
         have qq845 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430)
           (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq846 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ qq842 qq843 qq844) qq845
         have qq847 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨32, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq68) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨2000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))))))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 20480000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451385635968000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ qq215)) (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))
         let qq850 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)
         let qq851 := Cash.Proof.pre (Cash.L.Lg qq22) 1 Cash.Proof.eps
         let qq852 := Cash.Proof.node (Cash.Proof.node qq850 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq851)) qq436
         have qq853 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851) qq431
         have qq854 := @Cash.Proof.cLeaf ℝ qq6 qq851 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq855 := Cash.Proof.left1 _ _ _ _ _ qq854 (@Cash.Proof.azr ℝ qq6 qq850)
         have qq856 := Cash.Proof.both _ _ _ _ _ _ _ qq855 qq434 (@Cash.Proof.azr ℝ qq6 qq850)
         have qq857 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq22) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq20) qq506 qq853 qq856
         have qq858 := @Cash.L.weaken ℝ _ qq20 1 3 rfl (Cash.L.refute _ _ qq465)
         have qq859 := fun (qq849 : Cash.L.D qq852 3) => Cash.L.orClash _ _ _ _ qq857 qq858 qq849
         have qq860 := @Cash.L.unpackD ℝ qq6 qq852 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq859)
         have qq861 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq862 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq851) rfl
         have qq863 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)
         have qq864 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) qq863 (@Eq.refl Bool true)
         have qq865 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)
         have qq866 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq430)
         have qq867 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq864 qq862 qq865) qq861 qq866
         have qq868 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ qq6 qq3) (@Cash.Proof.normAtom ℝ qq6 (Real.log qq3))
         have qq869 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))
         have qq870 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq871 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq872 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq873 := Cash.L.sqLinked _ _ _ _ _ _ qq868 qq869 qq609 qq870 (Cash.Proof.left0 _ _ _ _ _ qq871 qq872)
         have qq874 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq875 := Cash.Proof.both _ _ _ _ _ _ _ qq871 qq874 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq876 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)
         have qq877 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq876 (@Eq.refl Bool true)
         have qq878 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq879 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq878 (@Eq.refl Bool true)
         let qq880 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)
         have qq881 := @Cash.Proof.aj ℝ qq6 qq880 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq882 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq877 qq879 qq881) (Cash.L.negD _ _ 4 qq875 (Cash.L.packD _ _ qq873))
         have qq883 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq880 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq882
         have qq884 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq860 qq867) qq883 (@Cash.Proof.both ℝ _ _ _ qq880 _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ qq880 _ _ (@Cash.Proof.aj ℝ _ _ qq880) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq885 := @Cash.Proof.aLeaf ℝ qq6 qq316 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq886 := @Cash.Proof.cLeaf ℝ qq6 qq316 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq887 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps))
         have qq888 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq82) qq362 qq885 (Cash.Proof.left1 _ _ _ _ _ qq886 qq887)
         have qq889 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40960000, 0, 0⟩) (⟨0, 81920000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq890 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)
         have qq891 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40960000, 0, 0⟩) (⟨40960000, 0, 0⟩) qq890 (@Eq.refl Bool true)
         have qq892 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316)
         have qq893 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq888)) (Cash.Proof.mulL _ _ _ _ _ _ qq891 qq889 qq892)
         have qq894 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq119
         have qq895 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq117
         have qq896 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq897 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq898 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))
         have qq899 := Cash.L.sqLinked _ _ _ _ _ _ qq894 qq895 qq263 qq896 (Cash.Proof.left1 _ _ _ _ _ qq897 qq898)
         have qq900 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)
         have qq901 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204800000000, 0, 0⟩) (⟨204800000000, 0, 0⟩) qq900 (@Eq.refl Bool true)
         have qq902 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)
         have qq903 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204800000000, 0, 0⟩) (⟨0, 409600000000, 0⟩) qq902 (@Eq.refl Bool true)
         have qq904 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq905 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq899)) (Cash.Proof.mulL _ _ _ _ _ _ qq901 qq903 qq904)
         have qq906 := Cash.Proof.hadd _ _ _ _ _ qq893 qq905 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq907 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq908 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq909 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq213)
         have qq910 := Cash.L.sqLinked _ _ _ _ _ _ qq743 qq211 qq200 qq907 (Cash.Proof.left0 _ _ _ _ _ qq908 qq909)
         have qq911 := Cash.Proof.both _ _ _ _ _ _ _ qq908 qq218 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq912 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq213) rfl
         have qq913 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq749 rfl
         have qq914 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq213)
         have qq915 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq913 qq912 qq914) (Cash.L.negD _ _ 4 qq911 (Cash.L.packD _ _ qq910))
         have qq916 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq213)) Cash.Proof.Kind.eq qq915
         have qq917 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2000000000000, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq213) rfl
         have qq918 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2000000000000, 0⟩) (⟨0, 2000000000000, 0⟩) qq749 rfl
         have qq919 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
         have qq920 := Cash.Proof.heqMul _ _ _ qq916 (Cash.Proof.mulL _ _ _ _ _ _ qq918 qq917 qq919)
         let qq922 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))) qq216
         have qq923 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) qq216
         have qq924 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq925 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))
         have qq926 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))
         have qq927 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq924 qq925) qq219 qq926
         have qq928 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq97) qq122 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq95) qq291 qq923 qq927
         have qq929 := @Cash.L.weaken ℝ _ qq95 1 3 rfl (Cash.L.refute _ _ qq250)
         have qq930 := @Cash.Proof.cLeaf ℝ qq6 qq215 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq931 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq932 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq933 := Cash.Proof.both _ _ _ _ _ _ _ qq931 qq932 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq934 := Cash.Proof.both _ _ _ _ _ _ _ qq933 qq930 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq936 := fun (qq921 : Cash.L.D qq922 3) => Cash.L.orClash _ _ _ _ qq928 qq929 (Cash.L.negD _ _ _ qq934 qq921)
         have qq937 := @Cash.L.unpackD ℝ qq6 qq922 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq936)
         have qq938 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq939 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 1600000000, 0⟩) qq728 rfl
         have qq940 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) qq553 rfl
         have qq941 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))
         have qq942 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215)
         have qq943 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq939 qq940 qq941) qq938 qq942
         have qq944 := Cash.Proof.hadd _ _ _ _ _ qq920 (Cash.Proof.heqMul _ _ _ qq937 qq943) (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq945 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))
         have qq946 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
           ⟨0, 81920000, 0⟩ qq316)
         have qq947 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
           ⟨0, 81920000, 0⟩ qq316))
         have qq948 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq945 qq946) qq947
         have qq949 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215)
         have qq950 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))) (Cash.Proof.leaf
           ⟨0, 81920000, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)))
         have qq951 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq906 qq944 (Cash.Proof.both _ _ _ _ _ _ _ qq948 qq949 qq950)
         have qq952 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))
         have qq953 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf
           ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)
         have qq954 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
           (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316)
         have qq955 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq952 qq953) qq954
         have qq956 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316))
         have qq957 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq958 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq430))
         have qq959 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 16, 0⟩ qq430))) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq960 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq957 qq958) qq959
         have qq961 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq851)) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316))) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ qq430))) (Cash.Proof.leaf
           ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq962 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq955 qq956) qq960 qq961
         have qq963 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq884 qq951 qq962
         have qq964 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq965 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq966 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))
         have qq967 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq16) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq14) qq514 qq964 (Cash.Proof.left1 _ _ _ _ _ qq965 qq966)
         have qq968 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)
         have qq969 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) qq968 (@Eq.refl Bool true)
         have qq970 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)
         have qq971 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) qq970 (@Eq.refl Bool true)
         have qq972 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
         have qq973 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq967)) (Cash.Proof.mulL _ _ _ _ _ _ qq969 qq971 qq972)
         have qq974 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq975 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq976 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq314)
         have qq977 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq89) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq87) qq301 qq974 (Cash.Proof.left0 _ _ _ _ _ qq975 qq976)
         have qq978 := Cash.Proof.both _ _ _ _ _ _ _ qq975 qq319 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq979 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq314) rfl
         have qq980 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq776 rfl
         have qq981 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq314)
         have qq982 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq980 qq979 qq981) (Cash.L.negD _ _ 4 qq978 (Cash.L.packD _ _ qq977))
         have qq983 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq314)) Cash.Proof.Kind.eq qq982
         have qq984 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 200000000, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq314) rfl
         have qq985 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 200000000, 0⟩) (⟨0, 200000000, 0⟩) qq776 rfl
         have qq986 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq314)
         have qq987 := Cash.Proof.heqMul _ _ _ qq983 (Cash.Proof.mulL _ _ _ _ _ _ qq985 qq984 qq986)
         have qq988 := Cash.Proof.hadd _ _ _ _ _ qq973 qq987 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq989 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq990 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq991 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq851)
         have qq992 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq24) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq22) qq503 qq989 (Cash.Proof.left0 _ _ _ _ _ qq990 qq991)
         have qq993 := @Cash.Proof.cLeaf ℝ qq6 qq851 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq994 := Cash.Proof.both _ _ _ _ _ _ _ qq990 qq993 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq995 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq851) rfl
         have qq996 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq642 rfl
         have qq997 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq851)
         have qq998 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq996 qq995 qq997) (Cash.L.negD _ _ 4 qq994 (Cash.L.packD _ _ qq992))
         have qq999 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq851)) Cash.Proof.Kind.eq qq998
         have qq1000 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq851) rfl
         have qq1001 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) qq642 rfl
         have qq1002 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16, 0, 0⟩ qq851)
         have qq1003 := Cash.Proof.heqMul _ _ _ qq999 (Cash.Proof.mulL _ _ _ _ _ _ qq1001 qq1000 qq1002)
         let qq1005 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)
         let qq1006 := Cash.Proof.pre (Cash.L.Lg qq36) 1 Cash.Proof.eps
         let qq1007 := Cash.Proof.node qq1005 (Cash.Proof.node qq436 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq1006))
         have qq1008 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1006) qq431
         have qq1009 := @Cash.Proof.cLeaf ℝ qq6 qq1006 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1010 := Cash.Proof.both _ _ _ _ _ _ _ qq434 qq1009 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1011 := Cash.Proof.left1 _ _ _ _ _ qq1010 (@Cash.Proof.azr ℝ qq6 qq1005)
         have qq1012 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq36) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq34) qq488 qq1008 qq1011
         have qq1013 := @Cash.L.weaken ℝ _ qq34 1 3 rfl (Cash.L.refute _ _ qq451)
         have qq1014 := fun (qq1004 : Cash.L.D qq1007 3) => Cash.L.orClash _ _ _ _ qq1012 qq1013 qq1004
         have qq1015 := @Cash.L.unpackD ℝ qq6 qq1007 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1014)
         have qq1016 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)
         have qq1017 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) qq1016 (@Eq.refl Bool true)
         have qq1018 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq1019 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1006) rfl
         have qq1020 := Cash.Proof.mulL _ _ _ _ _ _ qq1018 qq1019 (@Cash.Proof.aj ℝ _ _ _)
         have qq1021 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006))
         have qq1022 := Cash.Proof.heqMul _ _ _ qq1015 (Cash.Proof.mulL _ _ _ _ _ _ qq1017 qq1020 qq1021)
         have qq1023 := Cash.Proof.hadd _ _ _ _ _ qq1003 qq1022 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1024 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq988 qq1023 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1025 := @Cash.Proof.cLeaf ℝ qq6 qq851 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
         have qq1026 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps))
         have qq1027 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq314)) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq34) 1 Cash.Proof.eps))
         have qq1028 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1025 qq1026) qq1027
         have qq1029 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨40960000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf
           ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq314))
           (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))
         have qq1030 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
           (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨100000000, 0, 0⟩ qq314)) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316)
         have qq1031 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1028 qq1029) qq1030
         have qq1032 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))
         have qq1033 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps)))
         have qq1034 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))))
         have qq1035 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1032 qq1033) qq1034
         have qq1036 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq89) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨40960000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨204800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨2, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq314)) (Cash.Proof.leaf ⟨512, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 81920000, 0⟩ qq316))
         have qq1037 := Cash.Proof.both _ _ _ _ _ _ _ qq1035 qq1031 qq1036
         have qq1038 := @Cash.Proof.aLeaf ℝ qq6 qq430 (⟨0, 16, 0⟩) (⟨0, 512, 0⟩) (⟨0, 528, 0⟩) rfl
         have qq1039 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 528, 0⟩ qq430)
         have qq1040 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 528, 0⟩ qq430))
         have qq1041 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1038 qq1039) qq1040
         have qq1042 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq16) 1 Cash.Proof.eps))
         have qq1043 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1044 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 528, 0⟩ qq430))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq1045 := Cash.Proof.both _ _ _ _ _ _ _ qq1041 (Cash.Proof.right1 _ _ _ _ _ qq1042 qq1043) qq1044
         have qq1046 := Cash.Proof.both _ _ _ _ _ _ _ qq1037 qq1045 (@Cash.Proof.aj ℝ _ _ _)
         have qq1047 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq963 qq1024 qq1046
         have qq1048 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq113
         have qq1049 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq111
         have qq1050 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1051 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1052 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps))
         have qq1053 := Cash.L.sqLinked _ _ _ _ _ _ qq1048 qq1049 qq271 qq1050 (Cash.Proof.left1 _ _ _ _ _ qq1051 qq1052)
         have qq1054 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)
         have qq1055 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51200000000, 0, 0⟩) (⟨51200000000, 0, 0⟩) qq1054 (@Eq.refl Bool true)
         have qq1056 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)
         have qq1057 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51200000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) qq1056 (@Eq.refl Bool true)
         have qq1058 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
         have qq1059 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1053)) (Cash.Proof.mulL _ _ _ _ _ _ qq1055 qq1057 qq1058)
         have qq1060 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1061 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         let qq1062 := Cash.Proof.pre (Cash.L.Lg qq32) 1 Cash.Proof.eps
         have qq1063 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1062)
         have qq1064 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq34) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq32) qq491 qq1060 (Cash.Proof.left0 _ _ _ _ _ qq1061 qq1063)
         have qq1065 := @Cash.Proof.cLeaf ℝ qq6 qq1062 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1066 := Cash.Proof.both _ _ _ _ _ _ _ qq1061 qq1065 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1067 := Cash.L.negD _ _ 4 qq1066 (Cash.L.packD _ _ qq1064)
         have qq1068 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1062) rfl
         have qq1069 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1016 rfl
         have qq1070 := @Cash.Proof.aj ℝ qq6 qq1005 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1062)
         have qq1071 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1069 qq1068 qq1070) qq1067
         have qq1072 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1005 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1062)) Cash.Proof.Kind.eq qq1071
         have qq1073 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1062) rfl
         have qq1074 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) qq1016 rfl
         have qq1075 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062)
         have qq1076 := Cash.Proof.heqMul _ _ _ qq1072 (Cash.Proof.mulL _ _ _ _ _ _ qq1074 qq1073 qq1075)
         have qq1077 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq115
         have qq1078 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1079 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         let qq1080 := Cash.Proof.pre (Cash.L.Lg qq115) 1 Cash.Proof.eps
         have qq1081 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1080)
         have qq1082 := Cash.L.sqLinked _ _ _ _ _ _ qq895 qq1077 qq266 qq1078 (Cash.Proof.left0 _ _ _ _ _ qq1079 qq1081)
         have qq1083 := @Cash.Proof.cLeaf ℝ qq6 qq1080 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1084 := Cash.Proof.both _ _ _ _ _ _ _ qq1079 qq1083 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1085 := Cash.L.negD _ _ 4 qq1084 (Cash.L.packD _ _ qq1082)
         have qq1086 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1080) rfl
         have qq1087 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq900 rfl
         have qq1088 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1080)
         have qq1089 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1087 qq1086 qq1088) qq1085
         have qq1090 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1080)) Cash.Proof.Kind.eq qq1089
         have qq1091 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 204800000000, 0⟩) (⟨102400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1080) rfl
         have qq1092 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 204800000000, 0⟩) (⟨0, 204800000000, 0⟩) qq900 rfl
         have qq1093 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080)
         have qq1094 := Cash.Proof.heqMul _ _ _ qq1090 (Cash.Proof.mulL _ _ _ _ _ _ qq1092 qq1091 qq1093)
         have qq1095 := Cash.Proof.hadd _ _ _ _ _ qq1076 qq1094 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq1098 := fun (qq1096 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq314) qq322) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84)
           (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq87) qq313 qq318 _ _ 5 2 (@Cash.L.topD ℝ qq6 qq84) (Cash.L.refute _ _ qq258) qq312 (@Cash.L.negD ℝ _ _ _ 1 qq321 qq1096) rfl
         have qq1099 := Cash.L.negD _ _ _ qq321 (Cash.L.refute _ _ qq1098)
         have qq1100 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq314) qq317) Cash.Proof.Kind.ge qq1099
         have qq1101 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq314) rfl
         have qq1102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq1103 := Cash.Proof.mulL _ _ _ _ _ _ qq1101 qq1102 (@Cash.Proof.aj ℝ _ _ _)
         have qq1104 := Cash.Proof.hmul _ _ _ _ _ qq1100 (@Cash.Proof.hpos ℝ qq6 (⟨100000000, 0, 0⟩) rfl) qq1103
         have qq1105 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1095 qq1104 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq1106 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1059 qq1105 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1107 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1108 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1109 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
         have qq1110 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq82) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq80) qq364 qq1107 (Cash.Proof.left0 _ _ _ _ _ qq1108 qq1109)
         have qq1111 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1112 := Cash.Proof.both _ _ _ _ _ _ _ qq1108 qq1111 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1113 := Cash.L.negD _ _ 4 qq1112 (Cash.L.packD _ _ qq1110)
         have qq1114 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq890 rfl
         have qq1115 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq704 rfl
         have qq1116 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
         have qq1117 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1114 qq1115 qq1116) qq1113
         have qq1118 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq80) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1117
         have qq1119 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) qq890 rfl
         have qq1120 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960000, 0⟩) (⟨20480000, 0, 0⟩) qq704 rfl
         have qq1121 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
         have qq1122 := Cash.Proof.heqMul _ _ _ qq1118 (Cash.Proof.mulL _ _ _ _ _ _ qq1119 qq1120 qq1121)
         have qq1123 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq131
         have qq1124 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1125 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1126 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1127 := Cash.L.sqLinked _ _ _ _ _ _ qq1123 qq756 qq192 qq1124 (Cash.Proof.left1 _ _ _ _ _ qq1125 qq1126)
         have qq1128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8000000000000, 0, 0⟩) (⟨8000000000000, 0, 0⟩) qq762 rfl
         have qq1129 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)
         have qq1130 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8000000000000, 0, 0⟩) (⟨0, 16000000000000, 0⟩) qq1129 (@Eq.refl Bool true)
         have qq1131 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1132 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1127)) (Cash.Proof.mulL _ _ _ _ _ _ qq1128 qq1130 qq1131)
         have qq1133 := Cash.Proof.hadd _ _ _ _ _ qq1122 qq1132 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1134 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))
         have qq1135 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1136 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1137 := Cash.Proof.left1 _ _ _ _ _ qq1136 (@Cash.Proof.azr ℝ qq6 qq606)
         have qq1138 := Cash.L.sqLinked _ _ _ _ _ _ qq1134 qq628 qq614 qq1135 qq1137
         have qq1139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 7⟩) (⟨0, 1, 7⟩) qq634 rfl
         have qq1140 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq1141 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 7⟩) (⟨1, 0, 3⟩) qq1140 (@Eq.refl Bool true)
         have qq1142 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1143 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1138)) (Cash.Proof.mulL _ _ _ _ _ _ qq1139 qq1141 qq1142)
         have qq1144 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1145 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1146 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq1147 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1144 qq1145) qq1146
         have qq1148 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1149 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1133 qq1143 (Cash.Proof.left0 _ _ _ _ _ qq1147 qq1148)
         have qq1150 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1151 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1152 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
         have qq1153 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq14) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq9) qq516 qq1150 (Cash.Proof.left0 _ _ _ _ _ qq1151 qq1152)
         have qq1154 := Cash.Proof.both _ _ _ _ _ _ _ qq1151 qq527 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1155 := Cash.L.negD _ _ 4 qq1154 (Cash.L.packD _ _ qq1153)
         have qq1156 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq10) rfl
         have qq1157 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq968 rfl
         have qq1158 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq10)
         have qq1159 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1157 qq1156 qq1158) qq1155
         have qq1160 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq10)) Cash.Proof.Kind.eq qq1159
         have qq1161 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq10) rfl
         have qq1162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) qq968 rfl
         have qq1163 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
         have qq1164 := Cash.Proof.heqMul _ _ _ qq1160 (Cash.Proof.mulL _ _ _ _ _ _ qq1162 qq1161 qq1163)
         have qq1165 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))
         have qq1166 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
         have qq1167 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨1, 0, 0⟩ qq10))
         have qq1168 := Cash.Proof.both _ _ _ _ _ _ _ qq1165 qq1166 qq1167
         have qq1169 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)))
         have qq1170 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨1, 0, 0⟩ qq10)))) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1171 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1168 qq1169) qq1170
         have qq1172 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1149 qq1164 qq1171
         have qq1173 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have qq1174 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) qq1173 rfl
         have qq1175 := @Cash.Proof.epsL ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have qq1176 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) qq1175 (@Eq.refl Bool true)
         have qq1177 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
         have qq1178 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq1179 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ qq135 qq142 (@Cash.Proof.hpos ℝ qq6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ qq6 (⟨15625, 0, 0⟩) rfl) qq1174 qq1176 (Cash.Proof.left1 _ _ _ _ _ qq1177 qq1178) (@Eq.refl Bool true)
         have qq1180 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) qq538 rfl
         have qq1181 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
         have qq1182 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) qq1181 (@Eq.refl Bool true)
         have qq1183 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq1184 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1182 qq1180 qq1183) (Cash.L.packD _ _ qq1179)
         have qq1185 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1184
         have qq1186 := @Cash.Proof.hpos ℝ qq6 (⟨32000000000000, 0, 0⟩) rfl
         have qq1187 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 7960832000000000000, 17856⟩) qq538 rfl
         have qq1188 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨32000000000000, 0, 0⟩) qq1181 rfl
         have qq1189 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq1190 := Cash.Proof.hmul _ _ _ _ _ qq1185 qq1186 (Cash.Proof.mulL _ _ _ _ _ _ qq1188 qq1187 qq1189)
         have qq1191 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1192 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1193 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))
         have qq1194 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq66) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq64) qq384 qq1191 (Cash.Proof.left1 _ _ _ _ _ qq1192 qq1193)
         have qq1195 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)
         have qq1196 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨640000, 0, 0⟩) (⟨640000, 0, 0⟩) qq1195 (@Eq.refl Bool true)
         have qq1197 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)
         have qq1198 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨640000, 0, 0⟩) (⟨0, 1280000, 0⟩) qq1197 (@Eq.refl Bool true)
         have qq1199 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1200 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1194)) (Cash.Proof.mulL _ _ _ _ _ _ qq1196 qq1198 qq1199)
         have qq1201 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq1190 qq1200 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq1202 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))
         have qq1203 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1204 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq1205 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1202 qq1203) qq1204
         have qq1206 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)))
         have qq1207 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1208 := Cash.Proof.both _ _ _ _ _ _ _ qq1205 qq1206 qq1207
         have qq1209 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1172 qq1201 qq1208
         have qq1210 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps))
         have qq1211 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314) (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps))
         have qq1212 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq34) 1 Cash.Proof.eps))
         have qq1213 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq34) 1 Cash.Proof.eps)))
         have qq1214 := Cash.Proof.both _ _ _ _ _ _ _ qq1210 (Cash.Proof.left0 _ _ _ _ _ qq1211 qq1212) qq1213
         have qq1215 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1216 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314)) (Cash.Proof.leaf ⟨0, 512, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq1217 := Cash.Proof.both _ _ _ _ _ _ _ qq1214 qq1215 qq1216
         have qq1218 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf
           ⟨100000000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))))
         have qq1219 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1220 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq1221 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1222 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1219 qq1220) qq1221
         have qq1223 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40960000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 204800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 2, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 100000000, 0⟩ qq314)) (Cash.Proof.leaf ⟨0, 512, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps)))) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080))
           (Cash.Proof.leaf ⟨100000000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1224 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1217 qq1218) qq1222 qq1223
         have qq1225 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ qq1106 qq1209 qq1224
         have qq1226 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq82) 1 Cash.Proof.eps) (⟨40960000, 0, 0⟩) (⟨0, 40960000, 0⟩) rfl
         have qq1227 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq117) 1 Cash.Proof.eps) (⟨204800000000, 0, 0⟩) (⟨0, 204800000000, 0⟩) rfl
         have qq1228 := Cash.Proof.both _ _ _ _ _ _ _ qq1226 qq1227 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1229 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))
         have qq1230 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf
           ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))
         have qq1231 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1228 qq1229) qq1230
         have qq1232 := @Cash.Proof.cLeaf ℝ qq6 qq314 (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) rfl
         have qq1233 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq14) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
         have qq1234 := Cash.Proof.both _ _ _ _ _ _ _ qq1233 qq1232 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1235 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq34) 1 Cash.Proof.eps) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
         have qq1236 := Cash.Proof.both _ _ _ _ _ _ _ qq1234 qq1235 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1237 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
           (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps))))
         have qq1238 := Cash.Proof.both _ _ _ _ _ _ _ qq1231 qq1236 qq1237
         have qq1239 := @Cash.Proof.aLeaf ℝ qq6 qq316 (⟨0, 81920000, 0⟩) (⟨100000000, 0, 0⟩) (⟨18080000, 0, 0⟩) rfl
         have qq1240 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨18080000, 0, 0⟩ qq316)
         have qq1241 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨18080000, 0, 0⟩ qq316))
         have qq1242 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1239 qq1240) qq1241
         have qq1243 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨18080000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1244 := Cash.Proof.both _ _ _ _ _ _ _ qq1238 (Cash.Proof.right0 _ _ _ _ _ qq1242 qq1243) (@Cash.Proof.aj ℝ _ _ _)
         have qq1245 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1246 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))))
         have qq1247 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 7⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 32, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2000000000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.node (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213) (Cash.Proof.leaf ⟨1600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps)))) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080))
           (Cash.Proof.leaf ⟨18080000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨20480000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨8000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))))
         have qq1248 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1245 qq1246) qq1244 qq1247
         have qq1249 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq1250 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 1600000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq1251 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 1600000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 528, 0⟩ qq430))
         have qq1252 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1249 qq1250) qq1251
         have qq1253 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006) (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1254 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1255 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 7960832000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 1600000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 528, 0⟩ qq430))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq1256 := Cash.Proof.both _ _ _ _ _ _ _ qq1252 (Cash.Proof.left0 _ _ _ _ _ qq1253 qq1254) qq1255
         have qq1257 := Cash.Proof.both _ _ _ _ _ _ _ qq1248 qq1256 (@Cash.Proof.aj ℝ _ _ _)
         have qq1258 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ qq1047 qq1225 qq1257
         have qq1259 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq97) 1 Cash.Proof.eps) (⟨1600000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) rfl
         have qq1260 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq127) 1 Cash.Proof.eps) (⟨2000000000000, 0, 0⟩) (⟨0, 2000000000000, 0⟩) rfl
         have qq1261 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq89) 1 Cash.Proof.eps) (⟨200000000, 0, 0⟩) (⟨0, 200000000, 0⟩) rfl
         have qq1262 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))
         have qq1263 := Cash.Proof.both _ _ _ _ _ _ _ qq1260 (Cash.Proof.left0 _ _ _ _ _ qq1261 qq1262) qq1262
         have qq1264 := Cash.Proof.both _ _ _ _ _ _ _ qq1259 qq1263 qq1262
         have qq1265 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 8 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 7⟩) (⟨0, 1, 7⟩) rfl
         have qq1266 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps))
         have qq1267 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq24) 1 Cash.Proof.eps) (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
         have qq1268 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq1269 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1265 qq1266) (Cash.Proof.left0 _ _ _ _ _ qq1267 qq832) qq1268
         have qq1270 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))
         have qq1271 := Cash.Proof.both _ _ _ _ _ _ _ qq1269 qq1264 qq1270
         have qq1272 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨547206009595177582129920000, 0, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨800000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq416)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2560000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨1024, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq38) 1 Cash.Proof.eps)))
         have qq1273 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq80) 1 Cash.Proof.eps) (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
         have qq1274 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq124 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 8000000000000, 0⟩) (⟨8000000000000, 0, 0⟩) rfl
         have qq1275 := Cash.Proof.both _ _ _ _ _ _ _ qq1273 qq1274 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1276 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1277 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
         have qq1278 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1275 qq1276) qq1277
         have qq1279 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10))
           (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps)))
         have qq1280 := @Cash.Proof.aLeaf ℝ qq6 qq316 (⟨0, 12800000, 0⟩) (⟨18080000, 0, 0⟩) (⟨5280000, 0, 0⟩) rfl
         have qq1281 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨5280000, 0, 0⟩ qq316)
         have qq1282 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨5280000, 0, 0⟩ qq316))
         have qq1283 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1280 qq1281) qq1282
         have qq1284 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨102400000000, 0, 0⟩ qq1080)) (Cash.Proof.leaf ⟨5280000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1285 := Cash.Proof.both _ _ _ _ _ _ _ qq1283 (Cash.Proof.right0 _ _ _ _ _ qq1278 qq1279) qq1284
         have qq1286 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq95) 1 Cash.Proof.eps) (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) rfl
         have qq1287 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
         have qq1288 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)
         have qq1289 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1286 qq1287) qq1288
         have qq1290 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) qq880) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq213)) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ qq1062) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ qq1080))
           (Cash.Proof.leaf ⟨5280000, 0, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)) (Cash.Proof.node (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨640000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq1291 := Cash.Proof.both _ _ _ _ _ _ _ qq1289 qq1285 qq1290
         have qq1292 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1271 qq1272) qq1291 (@Cash.Proof.aj ℝ _ _ _)
         have qq1293 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq1294 := @Cash.Proof.aLeaf ℝ qq6 qq430 (⟨0, 1024, 0⟩) (⟨0, 528, 0⟩) (⟨0, 1552, 0⟩) rfl
         have qq1295 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq1296 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq107) 1 Cash.Proof.eps))
         have qq1297 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1294 qq1295) qq1296
         have qq1298 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq107) 1 Cash.Proof.eps)))
         have qq1299 := Cash.Proof.both _ _ _ _ _ _ _ qq1293 qq1297 qq1298
         have qq1300 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 789451385635968000000000000, 17856⟩) (⟨0, 7960832000000000000, 17856⟩)
           (⟨0, 789451393596800000000000000, 17856⟩) rfl
         have qq1301 := @Cash.Proof.aLeaf ℝ qq6 qq215 (⟨0, 25600000000, 0⟩) (⟨0, 1600000000, 0⟩) (⟨0, 27200000000, 0⟩) rfl
         have qq1302 := Cash.Proof.both _ _ _ _ _ _ _ qq1300 qq1301 (@Cash.Proof.aj ℝ _ _ _)
         have qq1303 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451393596800000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 27200000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq1304 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451393596800000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 27200000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 409600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))))
         have qq1305 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1302 qq1303) qq1299 qq1304
         have qq1306 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006)
         have qq1307 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006))
         have qq1308 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1309 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq1310 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1306 qq1307) qq1308 qq1309
         have qq1311 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 789451393596800000000000000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 27200000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1280000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 102400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 409600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1552, 0⟩ qq430) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16000000000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 64, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ qq784)) (Cash.Proof.leaf ⟨0, 512, 0⟩ qq1006)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 4, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))
         have qq1312 := Cash.Proof.both _ _ _ _ _ _ _ qq1305 qq1310 qq1311
         have qq1313 := Cash.Proof.both _ _ _ _ _ _ _ qq1292 qq1312 (@Cash.Proof.aj ℝ _ _ _)
         have qq1315 := @Cash.Proof.hpos ℝ qq6 (⟨50000000, 0, 34657358⟩) rfl
         have qq1316 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
         have qq1317 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq1318 := Cash.L.log2Lower _ _ qq135 (Cash.Proof.left0 _ _ _ _ _ qq1316 qq1317)
         have qq1319 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1320 := Cash.Proof.both _ _ _ _ _ _ _ qq1316 qq1319 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1321 := Cash.L.negD _ _ 1 qq1320 (Cash.L.packD _ _ qq1318)
         have qq1322 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq1323 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) qq538 rfl
         have qq1324 := Cash.Proof.mulL _ _ _ _ _ _ qq1322 qq1323 (@Cash.Proof.aj ℝ _ _ _)
         have qq1325 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
         have qq1326 := Cash.Proof.both _ _ _ _ _ _ _ qq162 qq1325 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1327 := Cash.L.negD _ _ _ qq1326 (Cash.L.posScaleD _ _ _ 2 qq1315 qq1324 qq1321)
         have qq1328 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt qq1327
         have qq1329 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 547206009595177582129920000, 17856⟩) (@Cash.Proof.epsL ℝ qq6 Cash.Proof.eps) rfl
         have qq1330 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨547206009595177582129920000, 0, 17856⟩) (⟨789451397025344000000000000, 0, 17856⟩) qq538 rfl
         have qq1331 := Cash.Proof.mulL _ _ _ _ _ _ qq1329 qq1330 (@Cash.Proof.aj ℝ _ _ _)
         have qq1332 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1333 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1334 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))
         have qq1335 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq30) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq28) qq496 qq1332 (Cash.Proof.left1 _ _ _ _ _ qq1333 qq1334)
         have qq1336 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)
         have qq1337 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) qq1336 (@Eq.refl Bool true)
         have qq1338 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)
         have qq1339 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) qq1338 (@Eq.refl Bool true)
         have qq1340 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
         have qq1341 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1335)) (Cash.Proof.mulL _ _ _ _ _ _ qq1337 qq1339 qq1340)
         have qq1342 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq1328 qq543 qq1331) qq1341 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq1343 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))
         have qq1344 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1345 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1346 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
         have qq1347 := Cash.L.sqLinked _ _ _ _ _ _ qq1343 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq55) qq397 qq1344 (Cash.Proof.left1 _ _ _ _ _ qq1345 qq1346)
         have qq1348 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)
         have qq1349 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) qq1348 (@Eq.refl Bool true)
         have qq1350 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)
         have qq1351 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) qq1350 (@Eq.refl Bool true)
         have qq1352 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1353 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1347)) (Cash.Proof.mulL _ _ _ _ _ _ qq1349 qq1351 qq1352)
         have qq1356 := fun (qq1354 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq213) qq221) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq122 qq211 qq212 qq217 _ _ 5 2 (@Cash.L.topD ℝ qq6 qq121) (Cash.L.refute _ _ qq187) qq210
           (@Cash.L.negD ℝ _ _ _ 1 qq220 qq1354) rfl
         have qq1357 := Cash.L.negD _ _ _ qq220 (Cash.L.refute _ _ qq1356)
         have qq1358 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq213) qq216) Cash.Proof.Kind.ge qq1357
         have qq1359 := @Cash.Proof.hpos ℝ qq6 (⟨1000000000000, 0, 0⟩) rfl
         have qq1360 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq213) rfl
         have qq1361 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (⟨1000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq1362 := Cash.Proof.mulL _ _ _ _ _ _ qq1360 qq1361 (@Cash.Proof.aj ℝ _ _ _)
         have qq1363 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1353 (Cash.Proof.hmul _ _ _ _ _ qq1358 qq1359 qq1362) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq1364 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213)
         have qq1365 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq215))
         have qq1366 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq215)))
           (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
         have qq1367 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq215))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1368 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1365 qq1366) qq1367
         have qq1369 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1000000000000, 0, 0⟩ qq215))) (Cash.Proof.leaf ⟨0, 256, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq30) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1370 := Cash.Proof.both _ _ _ _ _ _ _ qq1364 qq1368 qq1369
         have qq1371 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1342 qq1363 qq1370
         let qq1373 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1062) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) qq431)
         have qq1374 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1062) qq431
         have qq1375 := @Cash.Proof.cLeaf ℝ qq6 qq1062 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1376 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
         have qq1377 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
         have qq1378 := Cash.Proof.both _ _ _ _ _ _ _ qq1375 (Cash.Proof.left1 _ _ _ _ _ qq434 qq1376) qq1377
         have qq1379 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq32) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq30) qq493 qq1374 qq1378
         have qq1380 := @Cash.L.weaken ℝ _ qq30 1 3 rfl (Cash.L.refute _ _ qq455)
         have qq1381 := @Cash.Proof.cLeaf ℝ qq6 qq430 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1382 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1383 := Cash.Proof.both _ _ _ _ _ _ _ qq1382 qq1381 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1384 := Cash.Proof.both _ _ _ _ _ _ _ qq1065 qq1383 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1386 := fun (qq1372 : Cash.L.D qq1373 3) => Cash.L.orClash _ _ _ _ qq1379 qq1380 (Cash.L.negD _ _ _ qq1384 qq1372)
         have qq1387 := @Cash.L.unpackD ℝ qq6 qq1373 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1386)
         have qq1388 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1062) rfl
         have qq1389 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq1390 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) qq1338 rfl
         have qq1391 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq430)
         have qq1392 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 256, 0⟩ qq430))
         have qq1393 := Cash.Proof.mulL _ _ _ _ _ _ qq1388 (Cash.Proof.mulL _ _ _ _ _ _ qq1390 qq1389 qq1391) qq1392
         have qq1394 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1395 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1396 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1397 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq68) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq66) qq382 qq1394 (Cash.Proof.left0 _ _ _ _ _ qq1395 qq1396)
         have qq1398 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1399 := Cash.Proof.both _ _ _ _ _ _ _ qq1395 qq1398 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1400 := Cash.L.negD _ _ 4 qq1399 (Cash.L.packD _ _ qq1397)
         have qq1401 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq677 rfl
         have qq1402 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1197 rfl
         have qq1403 := @Cash.Proof.aj ℝ qq6 qq666 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1404 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1401 qq1402 qq1403) qq1400
         have qq1405 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq666 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1404
         have qq1406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) qq677 rfl
         have qq1407 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2560000, 0⟩) (⟨1280000, 0, 0⟩) qq1197 rfl
         have qq1408 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1409 := Cash.Proof.heqMul _ _ _ qq1405 (Cash.Proof.mulL _ _ _ _ _ _ qq1406 qq1407 qq1408)
         have qq1410 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1387 qq1393) qq1409 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         let qq1412 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1080) (Cash.Proof.node qq216 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq1413 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1080) qq216
         have qq1414 := @Cash.Proof.cLeaf ℝ qq6 qq1080 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1415 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
         have qq1416 := Cash.Proof.both _ _ _ _ _ _ _ qq1414 (Cash.Proof.left0 _ _ _ _ _ qq219 qq1415) qq1415
         have qq1417 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1077 qq122 qq1048 qq268 qq1413 qq1416
         have qq1418 := @Cash.L.weaken ℝ _ qq113 1 3 rfl (Cash.L.refute _ _ qq232)
         have qq1419 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1420 := Cash.Proof.both _ _ _ _ _ _ _ qq930 qq1419 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1421 := Cash.Proof.both _ _ _ _ _ _ _ qq1083 qq1420 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1423 := fun (qq1411 : Cash.L.D qq1412 3) => Cash.L.orClash _ _ _ _ qq1417 qq1418 (Cash.L.negD _ _ _ qq1421 qq1411)
         have qq1424 := @Cash.L.unpackD ℝ qq6 qq1412 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1423)
         have qq1425 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400000000, 0⟩) (⟨0, 102400000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1080) rfl
         have qq1426 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400000000, 0⟩) (⟨0, 102400000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq1427 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 102400000000, 0⟩) (⟨102400000000, 0, 0⟩) qq1056 rfl
         have qq1428 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
         have qq1429 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq1430 := Cash.Proof.mulL _ _ _ _ _ _ qq1425 (Cash.Proof.mulL _ _ _ _ _ _ qq1426 qq1427 qq1428) qq1429
         have qq1431 := @Cash.Proof.aLeaf ℝ qq6 qq430 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1432 := @Cash.Proof.cLeaf ℝ qq6 qq430 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1433 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))
         have qq1434 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq44) qq476 qq1431 (Cash.Proof.left1 _ _ _ _ _ qq1432 qq1433)
         have qq1435 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4096, 0, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq1436 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)
         have qq1437 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4096, 0, 0⟩) (⟨4096, 0, 0⟩) qq1436 (@Eq.refl Bool true)
         have qq1438 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq430)
         have qq1439 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1434)) (Cash.Proof.mulL _ _ _ _ _ _ qq1437 qq1435 qq1438)
         have qq1440 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))
         have qq1441 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)))
         have qq1442 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq430)
         have qq1443 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1440 qq1441) qq1442
         have qq1444 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 8192, 0⟩ qq430))
         have qq1445 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1424 qq1430) qq1439 (Cash.Proof.left1 _ _ _ _ _ qq1443 qq1444)
         have qq1446 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)
         have qq1447 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080))
         have qq1448 := @Cash.Proof.aLeaf ℝ qq6 qq430 (⟨0, 256, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8448, 0⟩) rfl
         have qq1449 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)))
         have qq1450 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1280000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq44) 1 Cash.Proof.eps))))
         have qq1451 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8448, 0⟩ qq430)
         have qq1452 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1449 qq1450) qq1448 qq1451
         have qq1453 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨0, 102400000000, 0⟩ qq1080))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨256, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8448, 0⟩ qq430))
         have qq1454 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1446 qq1447) qq1452 qq1453
         have qq1455 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1410 qq1445 qq1454
         have qq1456 := @Cash.Proof.aLeaf ℝ qq6 qq215 (⟨1000000000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) (⟨897600000000, 0, 0⟩) rfl
         have qq1457 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215)
         have qq1458 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215))
         have qq1459 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1456 qq1457) qq1458
         have qq1460 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq30) 1 Cash.Proof.eps) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
         have qq1461 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps))
         have qq1462 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)))
         have qq1463 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1460 qq1461) qq1462
         have qq1464 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))
         have qq1465 := Cash.Proof.both _ _ _ _ _ _ _ qq1459 qq1463 qq1464
         have qq1466 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8448, 0⟩ qq430)
         have qq1467 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8448, 0⟩ qq430)) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1468 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1465 qq1466) qq1467
         have qq1469 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq1470 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080))
         have qq1471 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)))
         have qq1472 := Cash.Proof.both _ _ _ _ _ _ _ qq1469 qq1470 qq1471
         have qq1473 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨897600000000, 0, 0⟩ qq215))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 8448, 0⟩ qq430)) (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1474 := Cash.Proof.both _ _ _ _ _ _ _ qq1472 qq1468 qq1473
         have qq1475 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq1371 qq1455 qq1474
         have qq1476 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1477 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1478 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps))
         have qq1479 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq53) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq51) qq402 qq1476 (Cash.Proof.left1 _ _ _ _ _ qq1477 qq1478)
         have qq1480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) qq563 rfl
         have qq1481 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)
         have qq1482 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) qq1481 (@Eq.refl Bool true)
         have qq1483 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1484 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1479)) (Cash.Proof.mulL _ _ _ _ _ _ qq1480 qq1482 qq1483)
         have qq1485 := @Cash.Proof.aLeaf ℝ qq6 qq215 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1486 := @Cash.Proof.cLeaf ℝ qq6 qq215 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1487 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq1488 := Cash.L.sqLinked _ _ _ _ _ _ qq122 qq894 qq261 qq1485 (Cash.Proof.left0 _ _ _ _ _ qq1486 qq1487)
         have qq1489 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1490 := Cash.Proof.both _ _ _ _ _ _ _ qq1486 qq1489 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1491 := Cash.L.negD _ _ 4 qq1490 (Cash.L.packD _ _ qq1488)
         have qq1492 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq1493 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq902 rfl
         have qq1494 := @Cash.Proof.aj ℝ qq6 qq216 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq1495 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1492 qq1493 qq1494) qq1491
         have qq1496 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq216 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1495
         have qq1497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819200000000, 0⟩) (⟨0, 819200000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq1498 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 819200000000, 0⟩) (⟨409600000000, 0, 0⟩) qq902 rfl
         have qq1499 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 819200000000, 0⟩ qq215) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))
         have qq1500 := Cash.Proof.heqMul _ _ _ qq1496 (Cash.Proof.mulL _ _ _ _ _ _ qq1497 qq1498 qq1499)
         have qq1501 := Cash.Proof.hadd _ _ _ _ _ qq1484 qq1500 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1502 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq103
         have qq1503 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq101
         have qq1504 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1505 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1506 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))
         have qq1507 := Cash.L.sqLinked _ _ _ _ _ _ qq1502 qq1503 qq283 qq1504 (Cash.Proof.left1 _ _ _ _ _ qq1505 qq1506)
         have qq1508 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)
         have qq1509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨6400000000, 0, 0⟩) (⟨6400000000, 0, 0⟩) qq1508 (@Eq.refl Bool true)
         have qq1510 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)
         have qq1511 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨6400000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) qq1510 (@Eq.refl Bool true)
         have qq1512 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps))
         have qq1513 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1507)) (Cash.Proof.mulL _ _ _ _ _ _ qq1509 qq1511 qq1512)
         have qq1514 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1501 qq1513 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _))
         have qq1517 := fun (qq1515 : Cash.L.D (Cash.Proof.node qq417 qq436) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq46)
           (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq48) qq428 qq432 _ _ 5 2 (@Cash.L.topD ℝ qq6 qq46) (Cash.L.refute _ _ qq421) qq427 (@Cash.L.negD ℝ _ _ _ 1 qq435 qq1515) rfl
         have qq1518 := Cash.L.negD _ _ _ qq435 (Cash.L.refute _ _ qq1517)
         have qq1519 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ qq416) qq431) Cash.Proof.Kind.ge qq1518
         have qq1520 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq416) rfl
         have qq1521 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq430) rfl
         have qq1522 := Cash.Proof.mulL _ _ _ _ _ _ qq1520 qq1521 (@Cash.Proof.aj ℝ _ _ _)
         have qq1523 := Cash.Proof.hmul _ _ _ _ _ qq1519 (@Cash.Proof.hpos ℝ qq6 (⟨10000, 0, 0⟩) rfl) qq1522
         let qq1525 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)) qq317) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq1526 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)) qq317
         have qq1527 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1528 := Cash.Proof.both _ _ _ _ _ _ _ qq1527 qq320 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1529 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq1530 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq74) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq72) qq374 qq1526
           (Cash.Proof.left0 _ _ _ _ _ qq1528 qq1529)
         have qq1531 := @Cash.L.weaken ℝ _ qq72 1 3 rfl (Cash.L.refute _ _ qq337)
         have qq1532 := @Cash.Proof.cLeaf ℝ qq6 qq316 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1533 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1534 := Cash.Proof.both _ _ _ _ _ _ _ qq1533 qq1532 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1535 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1536 := Cash.Proof.both _ _ _ _ _ _ _ qq1534 qq1535 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1538 := fun (qq1524 : Cash.L.D qq1525 3) => Cash.L.orClash _ _ _ _ qq1530 qq1531 (Cash.L.negD _ _ _ qq1536 qq1524)
         have qq1539 := @Cash.L.unpackD ℝ qq6 qq1525 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1538)
         have qq1540 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq1541 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) qq572 rfl
         have qq1542 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq316)
         have qq1543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) qq739 rfl
         have qq1544 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq316)) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq1545 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq1541 qq1540 qq1542) qq1543 qq1544
         have qq1546 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1523 (Cash.Proof.heqMul _ _ _ qq1539 qq1545) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
         have qq1547 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1548 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1549 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))
         have qq1550 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq62) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq60) qq389 qq1547 (Cash.Proof.left1 _ _ _ _ _ qq1548 qq1549)
         have qq1551 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)
         have qq1552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160000, 0, 0⟩) (⟨160000, 0, 0⟩) qq1551 (@Eq.refl Bool true)
         have qq1553 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)
         have qq1554 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨160000, 0, 0⟩) (⟨0, 320000, 0⟩) qq1553 (@Eq.refl Bool true)
         have qq1555 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1556 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1550)) (Cash.Proof.mulL _ _ _ _ _ _ qq1552 qq1554 qq1555)
         have qq1557 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq1546 qq1556 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1558 := @Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq109
         have qq1559 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1560 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1561 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps))
         have qq1562 := Cash.L.sqLinked _ _ _ _ _ _ qq1558 qq587 qq276 qq1559 (Cash.Proof.left1 _ _ _ _ _ qq1560 qq1561)
         have qq1563 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25600000000, 0, 0⟩) (⟨25600000000, 0, 0⟩) qq600 rfl
         have qq1564 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)
         have qq1565 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) qq1564 (@Eq.refl Bool true)
         have qq1566 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))
         have qq1567 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1562)) (Cash.Proof.mulL _ _ _ _ _ _ qq1563 qq1565 qq1566)
         have qq1568 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1569 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq6 (Real.log qq3)) qq1568
         have qq1570 := @Cash.Proof.cLeaf ℝ qq6 qq11 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1571 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) qq1570
         have qq1572 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
         have qq1573 := Cash.Proof.normSub _ _ _ _ _ qq1569 qq1571 qq1572
         have qq1574 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ qq1573 (And.right (And.right (Cash.L.Rules.inv qq3)))
         have qq1575 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1576 := Cash.Proof.both _ _ _ _ _ _ _ qq1575 qq528 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1577 := Cash.L.negD _ _ 4 qq1576 (Cash.L.packD _ _ qq1574)
         have qq1578 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq880 qq531) Cash.Proof.Kind.eq qq1577
         have qq1579 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq11) rfl
         have qq1580 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) qq876 rfl
         have qq1581 := Cash.Proof.heqMul _ _ _ qq1578 (Cash.Proof.mulL _ _ _ _ _ _ qq1580 qq1579 qq1572)
         have qq1582 := Cash.Proof.hadd _ _ _ _ _ qq1567 qq1581 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1583 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1557 qq1582 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1584 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq430)
           (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)))
         have qq1585 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 819200000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11))))
         have qq1586 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))
         have qq1587 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1588 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1589 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1586 qq1587) qq1588
         have qq1590 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 819200000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq62) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))
         have qq1591 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1584 qq1585) qq1589 qq1590
         have qq1592 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 819200000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)))))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))))
         have qq1593 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ qq1514 qq1583 (Cash.Proof.right1 _ _ _ _ _ qq1591 qq1592)
         have qq1594 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)
         have qq1595 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq74) 1 Cash.Proof.eps))
         have qq1596 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))
         have qq1597 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1594 qq1595) qq1596
         have qq1598 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps))
         have qq1599 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq316)
         have qq1600 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ qq316))
         have qq1601 := Cash.Proof.both _ _ _ _ _ _ _ qq1598 qq1599 qq1600
         have qq1602 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre
           (Real.log qq3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf
           ⟨0, 5120000, 0⟩ qq316)))
         have qq1603 := Cash.Proof.both _ _ _ _ _ _ _ qq1597 qq1601 qq1602
         have qq1604 := @Cash.Proof.aLeaf ℝ qq6 qq215 (⟨897600000000, 0, 0⟩) (⟨0, 819200000000, 0⟩) (⟨78400000000, 0, 0⟩) rfl
         have qq1605 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨78400000000, 0, 0⟩ qq215)
         have qq1606 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨78400000000, 0, 0⟩ qq215))
         have qq1607 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1604 qq1605) qq1606
         have qq1608 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨78400000000, 0, 0⟩ qq215)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))
         have qq1609 := @Cash.Proof.aLeaf ℝ qq6 qq430 (⟨0, 8448, 0⟩) (⟨10000, 0, 0⟩) (⟨1552, 0, 0⟩) rfl
         have qq1610 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))
         have qq1611 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq60) 1 Cash.Proof.eps))
         have qq1612 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1609 qq1610) qq1611
         have qq1613 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11))
         have qq1614 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430)
           (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)))
         have qq1615 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1612 qq1613) qq1614
         have qq1616 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1607 qq1608) qq1615 (@Cash.Proof.aj ℝ _ _ _)
         have qq1617 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1618 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))
         have qq1619 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 320000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1620 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1617 qq1618) qq1619
         have qq1621 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨789451397025344000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨128, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨40000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨78400000000, 0, 0⟩ qq215))) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq113) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨4096, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨6400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq60) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11))))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 12800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 80000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 320000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 20000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)))
         have qq1622 := Cash.Proof.both _ _ _ _ _ _ _ qq1616 qq1620 qq1621
         have qq1623 := Cash.Proof.both _ _ _ _ _ _ _ qq1603 qq1622 (@Cash.Proof.aj ℝ _ _ _)
         have qq1624 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1475 qq1593 qq1623
         have qq1625 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1626 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1627 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps))
         have qq1628 := Cash.L.sqLinked _ _ _ _ _ _ qq588 qq1502 qq281 qq1625 (Cash.Proof.left0 _ _ _ _ _ qq1626 qq1627)
         have qq1629 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1630 := Cash.Proof.both _ _ _ _ _ _ _ qq1626 qq1629 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1631 := Cash.L.negD _ _ 4 qq1630 (Cash.L.packD _ _ qq1628)
         have qq1632 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq597 rfl
         have qq1633 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1510 rfl
         have qq1634 := @Cash.Proof.aj ℝ qq6 qq585 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps))
         have qq1635 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1632 qq1633 qq1634) qq1631
         have qq1636 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq585 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1635
         have qq1637 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) qq597 rfl
         have qq1638 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25600000000, 0⟩) (⟨12800000000, 0, 0⟩) qq1510 rfl
         have qq1639 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps))
         have qq1640 := Cash.Proof.heqMul _ _ _ qq1636 (Cash.Proof.mulL _ _ _ _ _ _ qq1637 qq1638 qq1639)
         have qq1641 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1642 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         let qq1643 := Cash.Proof.pre (Cash.L.Lg qq42) 1 Cash.Proof.eps
         have qq1644 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1643)
         have qq1645 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq44) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq42) qq478 qq1641 (Cash.Proof.left0 _ _ _ _ _ qq1642 qq1644)
         have qq1646 := @Cash.Proof.cLeaf ℝ qq6 qq1643 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1647 := Cash.Proof.both _ _ _ _ _ _ _ qq1642 qq1646 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1648 := Cash.L.negD _ _ 4 qq1647 (Cash.L.packD _ _ qq1645)
         have qq1649 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1643) rfl
         have qq1650 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1436 rfl
         have qq1651 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1643)
         have qq1652 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1650 qq1649 qq1651) qq1648
         have qq1653 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1643)) Cash.Proof.Kind.eq qq1652
         have qq1654 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 4096, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1643) rfl
         have qq1655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 4096, 0⟩) (⟨0, 4096, 0⟩) qq1436 rfl
         have qq1656 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨2048, 0, 0⟩ qq1643)
         have qq1657 := Cash.Proof.heqMul _ _ _ qq1653 (Cash.Proof.mulL _ _ _ _ _ _ qq1655 qq1654 qq1656)
         have qq1659 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1660 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
         let qq1661 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq171
         have qq1662 := Cash.Proof.left0 _ _ _ _ _ qq1660 (@Cash.Proof.azl ℝ qq6 qq1661)
         have qq1663 := Cash.Proof.both _ _ _ _ _ _ _ qq1659 qq1662 (@Cash.Proof.azl ℝ qq6 qq1661)
         have qq1665 := fun (qq1658 : Cash.L.D (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨6, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq171))) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq134 qq144 qq146 qq1663 _ _ _ 2
           (@Cash.L.topD ℝ qq6 qq133) qq149 qq168 (Cash.L.negD _ _ _ qq174 qq1658) (@Eq.refl Bool true)
         have qq1666 := Cash.L.negD _ _ _ qq174 (Cash.L.refute _ _ qq1665)
         have qq1667 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) qq1661)) Cash.Proof.Kind.ge qq1666
         have qq1668 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 32000000000000, 0⟩) qq1181 rfl
         have qq1669 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨0, 192000000000000, 0⟩) qq538 rfl
         have qq1670 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (⟨32000000000000, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
         have qq1671 := Cash.Proof.mulL _ _ _ _ _ _ qq1669 qq1670 (@Cash.Proof.aj ℝ _ _ _)
         have qq1672 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨32000000000000, 0, 0⟩ qq171))
         have qq1673 := Cash.Proof.hmul _ _ _ _ _ qq1667 qq1186 (Cash.Proof.mulL _ _ _ _ _ _ qq1668 qq1671 qq1672)
         let qq1675 := Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node qq216 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)))
         have qq1676 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) qq216
         have qq1677 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1678 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))
         have qq1679 := Cash.Proof.both _ _ _ _ _ _ _ qq1677 (Cash.Proof.left0 _ _ _ _ _ qq219 qq1678) qq1678
         have qq1680 := Cash.L.prodLinked _ _ _ _ _ _ _ _ qq1049 qq122 qq1558 qq273 qq1676 qq1679
         have qq1681 := @Cash.L.weaken ℝ _ qq109 1 3 rfl (Cash.L.refute _ _ qq236)
         have qq1682 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1683 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1684 := Cash.Proof.both _ _ _ _ _ _ _ qq930 qq1683 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1685 := Cash.Proof.both _ _ _ _ _ _ _ qq1682 qq1684 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1687 := fun (qq1674 : Cash.L.D qq1675 3) => Cash.L.orClash _ _ _ _ qq1680 qq1681 (Cash.L.negD _ _ _ qq1685 qq1674)
         have qq1688 := @Cash.L.unpackD ℝ qq6 qq1675 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1687)
         have qq1689 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) qq1054 rfl
         have qq1690 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨0, 51200000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq215) rfl
         have qq1691 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) qq1564 rfl
         have qq1692 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps))
         have qq1693 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215) (Cash.Proof.leaf ⟨51200000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)))
         have qq1694 := Cash.Proof.mulL _ _ _ _ _ _ qq1689 (Cash.Proof.mulL _ _ _ _ _ _ qq1690 qq1691 qq1692) qq1693
         have qq1695 := @Cash.Proof.aLeaf ℝ qq6 qq171 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1696 := @Cash.Proof.cLeaf ℝ qq6 qq171 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1697 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1698 := Cash.L.sqLinked _ _ _ _ _ _ qq134 qq1123 qq190 qq1695 (Cash.Proof.left0 _ _ _ _ _ qq1696 qq1697)
         have qq1699 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1700 := Cash.Proof.both _ _ _ _ _ _ _ qq1696 qq1699 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1701 := Cash.L.negD _ _ 4 qq1700 (Cash.L.packD _ _ qq1698)
         have qq1702 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
         have qq1703 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1129 rfl
         have qq1704 := @Cash.Proof.aj ℝ qq6 qq1661 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1705 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1702 qq1703 qq1704) qq1701
         have qq1706 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq1661 (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1705
         have qq1707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32000000000000, 0⟩) (⟨0, 32000000000000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq171) rfl
         have qq1708 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32000000000000, 0⟩) (⟨16000000000000, 0, 0⟩) qq1129 rfl
         have qq1709 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ qq171) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1710 := Cash.Proof.heqMul _ _ _ qq1706 (Cash.Proof.mulL _ _ _ _ _ _ qq1707 qq1708 qq1709)
         have qq1711 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq1712 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ qq171) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1713 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ qq171) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))))
         have qq1714 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1711 qq1712) qq1713
         have qq1715 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215) (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 32000000000000, 0⟩ qq171) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq131) 1 Cash.Proof.eps)))))
         have qq1716 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ qq1688 qq1694) qq1710 (Cash.Proof.left1 _ _ _ _ _ qq1714 qq1715)
         have qq1717 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq111) 1 Cash.Proof.eps))
         have qq1718 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)
         have qq1719 := @Cash.Proof.cLeaf ℝ qq6 qq171 (⟨32000000000000, 0, 0⟩) (⟨0, 32000000000000, 0⟩) rfl
         have qq1720 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1721 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215))
           (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1722 := Cash.Proof.both _ _ _ _ _ _ _ qq1718 (Cash.Proof.right0 _ _ _ _ _ qq1719 qq1720) qq1721
         have qq1723 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq131) 1 Cash.Proof.eps))))
         have qq1724 := Cash.Proof.both _ _ _ _ _ _ _ qq1717 qq1722 qq1723
         have qq1725 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1673 qq1716 qq1724
         have qq1726 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1657 qq1725 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq1727 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ qq1640 qq1726 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
           (@Cash.Proof.aj ℝ _ _ _))
         have qq1728 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1729 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         let qq1730 := Cash.Proof.pre (Cash.L.Lg qq18) 1 Cash.Proof.eps
         have qq1731 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1730)
         have qq1732 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq20) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq18) qq509 qq1728 (Cash.Proof.left0 _ _ _ _ _ qq1729 qq1731)
         have qq1733 := @Cash.Proof.cLeaf ℝ qq6 qq1730 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1734 := Cash.Proof.both _ _ _ _ _ _ _ qq1729 qq1733 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1735 := Cash.L.negD _ _ 4 qq1734 (Cash.L.packD _ _ qq1732)
         have qq1736 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1730) rfl
         have qq1737 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq863 rfl
         have qq1738 := @Cash.Proof.aj ℝ qq6 qq850 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1730)
         have qq1739 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1737 qq1736 qq1738) qq1735
         have qq1740 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq850 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1730)) Cash.Proof.Kind.eq qq1739
         have qq1741 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1730) rfl
         have qq1742 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) qq863 rfl
         have qq1743 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730)
         have qq1744 := Cash.Proof.heqMul _ _ _ qq1740 (Cash.Proof.mulL _ _ _ _ _ _ qq1742 qq1741 qq1743)
         have qq1745 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1746 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1747 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq1748 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq28) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq26) qq498 qq1745 (Cash.Proof.left0 _ _ _ _ _ qq1746 qq1747)
         have qq1749 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1750 := Cash.Proof.both _ _ _ _ _ _ _ qq1746 qq1749 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1751 := Cash.L.negD _ _ 4 qq1750 (Cash.L.packD _ _ qq1748)
         have qq1752 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1336 rfl
         have qq1753 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq644 rfl
         have qq1754 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq1755 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1752 qq1753 qq1754) qq1751
         have qq1756 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1755
         have qq1757 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) qq1336 rfl
         have qq1758 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) qq644 rfl
         have qq1759 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq1760 := Cash.Proof.heqMul _ _ _ qq1756 (Cash.Proof.mulL _ _ _ _ _ _ qq1757 qq1758 qq1759)
         have qq1761 := Cash.Proof.hadd _ _ _ _ _ qq1744 qq1760 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1762 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1763 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1764 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1765 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq58) qq1343 qq395 qq1762 (Cash.Proof.left1 _ _ _ _ _ qq1763 qq1764)
         have qq1766 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) qq1350 rfl
         have qq1767 := @Cash.Proof.epsR ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)
         have qq1768 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) qq1767 (@Eq.refl Bool true)
         have qq1769 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1770 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1765)) (Cash.Proof.mulL _ _ _ _ _ _ qq1766 qq1768 qq1769)
         have qq1771 := @Cash.Proof.aLeaf ℝ qq6 qq1643 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1772 := @Cash.Proof.cLeaf ℝ qq6 qq1643 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1773 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq784)
         have qq1774 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq42) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq40) qq481 qq1771 (Cash.Proof.left0 _ _ _ _ _ qq1772 qq1773)
         have qq1775 := @Cash.Proof.cLeaf ℝ qq6 qq784 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1776 := Cash.Proof.both _ _ _ _ _ _ _ qq1772 qq1775 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1777 := Cash.L.negD _ _ 4 qq1776 (Cash.L.packD _ _ qq1774)
         have qq1778 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1643) rfl
         have qq1779 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq784) rfl
         have qq1780 := Cash.Proof.mulL _ _ _ _ _ _ qq1778 qq1779 (@Cash.Proof.aj ℝ _ _ _)
         have qq1781 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) qq1780 qq1777
         have qq1782 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1643) (Cash.Proof.leaf ⟨0, 1, 1⟩ qq784)) Cash.Proof.Kind.eq qq1781
         have qq1783 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1643) rfl
         have qq1784 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq784) rfl
         have qq1785 := Cash.Proof.mulL _ _ _ _ _ _ qq1783 qq1784 (@Cash.Proof.aj ℝ _ _ _)
         have qq1786 := Cash.Proof.hadd _ _ _ _ _ qq1770 (Cash.Proof.heqMul _ _ _ qq1782 qq1785) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1787 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1788 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1789 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1790 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq64) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq62) qq387 qq1787 (Cash.Proof.left0 _ _ _ _ _ qq1788 qq1789)
         have qq1791 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1792 := Cash.Proof.both _ _ _ _ _ _ _ qq1788 qq1791 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1793 := Cash.L.negD _ _ 4 qq1792 (Cash.L.packD _ _ qq1790)
         have qq1794 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1195 rfl
         have qq1795 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1553 rfl
         have qq1796 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1797 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1794 qq1795 qq1796) qq1793
         have qq1798 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq62) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1797
         have qq1799 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) qq1195 rfl
         have qq1800 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640000, 0⟩) (⟨320000, 0, 0⟩) qq1553 rfl
         have qq1801 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1802 := Cash.Proof.heqMul _ _ _ qq1798 (Cash.Proof.mulL _ _ _ _ _ _ qq1799 qq1800 qq1801)
         have qq1803 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))
         have qq1804 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))
         have qq1805 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 160000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1806 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1803 qq1804) qq1805
         have qq1807 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1808 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1786 qq1802 (Cash.Proof.right1 _ _ _ _ _ qq1806 qq1807)
         have qq1809 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq62) 1 Cash.Proof.eps)))
         have qq1810 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784))
           (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))
         have qq1811 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1812 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1809 qq1810) qq1811
         have qq1813 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 160000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1814 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))
         have qq1815 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))) (Cash.Proof.leaf ⟨0, 160000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))))
         have qq1816 := Cash.Proof.both _ _ _ _ _ _ _ qq1814 (Cash.Proof.left1 _ _ _ _ _ qq1812 qq1813) qq1815
         have qq1817 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1761 qq1808 qq1816
         have qq1818 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1819 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1820 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1006)
         have qq1821 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq38) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq36) qq486 qq1818 (Cash.Proof.left0 _ _ _ _ _ qq1819 qq1820)
         have qq1822 := @Cash.Proof.cLeaf ℝ qq6 qq1006 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1823 := Cash.Proof.both _ _ _ _ _ _ _ qq1819 qq1822 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1824 := Cash.L.negD _ _ 4 qq1823 (Cash.L.packD _ _ qq1821)
         have qq1825 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ qq6 qq1006) rfl
         have qq1826 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq794 rfl
         have qq1827 := @Cash.Proof.aj ℝ qq6 qq783 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1006)
         have qq1828 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1826 qq1825 qq1827) qq1824
         have qq1829 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node qq783 (Cash.Proof.leaf ⟨0, 1, 1⟩ qq1006)) Cash.Proof.Kind.eq qq1828
         have qq1830 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1006) rfl
         have qq1831 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) qq794 rfl
         have qq1832 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)
         have qq1833 := Cash.Proof.heqMul _ _ _ qq1829 (Cash.Proof.mulL _ _ _ _ _ _ qq1831 qq1830 qq1832)
         have qq1834 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)
         have qq1835 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))
         have qq1836 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1837 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1834 qq1835) qq1836
         have qq1838 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))
           (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1839 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))
         have qq1840 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 2048, 0⟩ qq1643) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf
           ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))))
         have qq1841 := Cash.Proof.both _ _ _ _ _ _ _ qq1839 (Cash.Proof.left1 _ _ _ _ _ qq1837 qq1838) qq1840
         have qq1842 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ qq1817 qq1833 qq1841
         have qq1843 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))
         have qq1844 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps))
         have qq1845 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))
         have qq1846 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1847 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1844 qq1845) qq1846
         have qq1848 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node
           (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq1849 := Cash.Proof.both _ _ _ _ _ _ _ qq1843 qq1847 qq1848
         have qq1850 := @Cash.Proof.cLeaf ℝ qq6 qq1643 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
         have qq1851 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))
         have qq1852 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1850 qq1720) qq1851
         have qq1853 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730)
           (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))
         have qq1854 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730)
           (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)))
           (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1855 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1852 qq1853) qq1854
         have qq1856 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq28) 1 Cash.Proof.eps))
         have qq1857 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)
         have qq1858 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))
         have qq1859 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1856 qq1857) qq1858
         have qq1860 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)) (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))) (Cash.Proof.node
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨8, 0, 0⟩ qq1730)
           (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)))
           (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1861 := Cash.Proof.both _ _ _ _ _ _ _ qq1859 qq1855 qq1860
         have qq1862 := Cash.Proof.both _ _ _ _ _ _ _ qq1849 qq1861 (@Cash.Proof.aj ℝ _ _ _)
         have qq1863 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1727 qq1842 qq1862
         have qq1864 := @Cash.Proof.aLeaf ℝ qq6 qq1730 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1865 := @Cash.Proof.cLeaf ℝ qq6 qq1730 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1866 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
         have qq1867 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq18) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq16) qq511 qq1864 (Cash.Proof.left0 _ _ _ _ _ qq1865 qq1866)
         have qq1868 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1869 := Cash.Proof.both _ _ _ _ _ _ _ qq1865 qq1868 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1870 := Cash.L.negD _ _ 4 qq1869 (Cash.L.packD _ _ qq1867)
         have qq1871 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1730) rfl
         have qq1872 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq970 rfl
         have qq1873 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
         have qq1874 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1871 qq1872 qq1873) qq1870
         have qq1875 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ qq1730) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1874
         have qq1876 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq1730) rfl
         have qq1877 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) qq970 rfl
         have qq1878 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps))
         have qq1879 := Cash.Proof.heqMul _ _ _ qq1875 (Cash.Proof.mulL _ _ _ _ _ _ qq1876 qq1877 qq1878)
         have qq1880 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1881 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1882 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1883 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq55) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq53) qq400 qq1880 (Cash.Proof.left0 _ _ _ _ _ qq1881 qq1882)
         have qq1884 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1885 := Cash.Proof.both _ _ _ _ _ _ _ qq1881 qq1884 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1886 := Cash.L.negD _ _ 4 qq1885 (Cash.L.packD _ _ qq1883)
         have qq1887 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1348 rfl
         have qq1888 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq1481 rfl
         have qq1889 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1890 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1887 qq1888 qq1889) qq1886
         have qq1891 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq53) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1890
         have qq1892 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000, 0⟩) (⟨0, 40000, 0⟩) qq1348 rfl
         have qq1893 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000, 0⟩) (⟨20000, 0, 0⟩) qq1481 rfl
         have qq1894 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
         have qq1895 := Cash.Proof.heqMul _ _ _ qq1891 (Cash.Proof.mulL _ _ _ _ _ _ qq1892 qq1893 qq1894)
         have qq1896 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1897 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1898 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1899 := Cash.L.sqLinked _ _ _ _ _ _ qq869 qq1134 qq611 qq1896 (Cash.Proof.left1 _ _ _ _ _ qq1897 qq1898)
         have qq1900 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) (⟨0, 1, 3⟩) qq1140 rfl
         have qq1901 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 1, 3⟩) (⟨1, 0, 1⟩) qq878 rfl
         have qq1902 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1903 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ qq1899)) (Cash.Proof.mulL _ _ _ _ _ _ qq1900 qq1901 qq1902)
         have qq1904 := Cash.Proof.hadd _ _ _ _ _ qq1895 qq1903 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1905 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1906 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))
         have qq1907 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))))
         have qq1908 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1905 qq1906) qq1907
         have qq1909 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node
           (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))))))
         have qq1910 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ qq1879 qq1904 (Cash.Proof.right1 _ _ _ _ _ qq1908 qq1909)
         let qq1912 := Cash.Proof.node qq317 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1913 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) qq317
         have qq1914 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1915 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1916 := Cash.Proof.both _ _ _ _ _ _ _ qq320 (Cash.Proof.left0 _ _ _ _ _ qq1914 qq1915) qq1915
         have qq1917 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq60) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq84) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq58) qq392 qq1913 qq1916
         have qq1918 := @Cash.L.weaken ℝ _ qq58 1 3 rfl (Cash.L.refute _ _ qq351)
         have qq1919 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1920 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
         have qq1921 := Cash.Proof.both _ _ _ _ _ _ _ qq1919 qq1920 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1922 := Cash.Proof.both _ _ _ _ _ _ _ qq1532 qq1921 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1924 := fun (qq1911 : Cash.L.D qq1912 3) => Cash.L.orClash _ _ _ _ qq1917 qq1918 (Cash.L.negD _ _ _ qq1922 qq1911)
         have qq1925 := @Cash.L.unpackD ℝ qq6 qq1912 Cash.Proof.Kind.eq (Cash.L.refute _ _ qq1924)
         have qq1926 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ qq6 qq316) rfl
         have qq1927 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) qq1551 rfl
         have qq1928 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) qq1767 rfl
         have qq1929 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps))
         have qq1930 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq58) 1 Cash.Proof.eps)))
         have qq1931 := Cash.Proof.mulL _ _ _ _ _ _ qq1926 (Cash.Proof.mulL _ _ _ _ _ _ qq1927 qq1928 qq1929) qq1930
         have qq1932 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1933 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1934 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps))
         have qq1935 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq93) (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq91) qq296 qq1932 (Cash.Proof.left0 _ _ _ _ _ qq1933 qq1934)
         have qq1936 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1937 := Cash.Proof.both _ _ _ _ _ _ _ qq1933 qq1936 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1938 := Cash.L.negD _ _ 4 qq1937 (Cash.L.packD _ _ qq1935)
         have qq1939 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq551 rfl
         have qq1940 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq778 rfl
         have qq1941 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps))
         have qq1942 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1939 qq1940 qq1941) qq1938
         have qq1943 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq91) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1942
         have qq1944 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000000, 0⟩) (⟨0, 800000000, 0⟩) qq551 rfl
         have qq1945 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 800000000, 0⟩) (⟨400000000, 0, 0⟩) qq778 rfl
         have qq1946 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps))
         have qq1947 := Cash.Proof.heqMul _ _ _ qq1943 (Cash.Proof.mulL _ _ _ _ _ _ qq1944 qq1945 qq1946)
         have qq1948 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1949 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
         have qq1950 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))
         have qq1951 := Cash.L.sqLinked _ _ _ _ _ _ qq1503 (@Cash.L.linkAtom ℝ qq6 Cash.L.Rules.realLaw qq99) qq286 qq1948 (Cash.Proof.left0 _ _ _ _ _ qq1949 qq1950)
         have qq1952 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
         have qq1953 := Cash.Proof.both _ _ _ _ _ _ _ qq1949 qq1952 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq1954 := Cash.L.negD _ _ 4 qq1953 (Cash.L.packD _ _ qq1951)
         have qq1955 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) qq1508 rfl
         have qq1956 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) qq730 rfl
         have qq1957 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))
         have qq1958 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq1955 qq1956 qq1957) qq1954
         have qq1959 := @Cash.L.unpackD ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 1⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps))) Cash.Proof.Kind.eq qq1958
         have qq1960 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) qq1508 rfl
         have qq1961 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000000, 0⟩) (⟨3200000000, 0, 0⟩) qq730 rfl
         have qq1962 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))
         have qq1963 := Cash.Proof.heqMul _ _ _ qq1959 (Cash.Proof.mulL _ _ _ _ _ _ qq1960 qq1961 qq1962)
         have qq1964 := Cash.Proof.hadd _ _ _ _ _ qq1947 qq1963 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1965 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ qq1925 qq1931) qq1964 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
         have qq1966 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316)
         have qq1967 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))
         have qq1968 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)))
         have qq1969 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq58) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq1970 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf
           ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))
         have qq1971 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf
           ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps))))))
         have qq1972 := Cash.Proof.both _ _ _ _ _ _ _ qq1968 (Cash.Proof.left1 _ _ _ _ _ qq1969 qq1970) qq1971
         have qq1973 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316) (Cash.Proof.leaf ⟨0, 1, 3⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps))))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 8, 0⟩ qq1730) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨160000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))))))
         have qq1974 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq1966 qq1967) qq1972 qq1973
         have qq1975 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ qq1910 qq1965 qq1974
         have qq1976 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))
         have qq1977 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316)
         have qq1978 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq1979 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩
           (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq1980 := Cash.Proof.both _ _ _ _ _ _ _ qq1977 qq1978 qq1979
         have qq1981 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq1982 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩ qq316)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre
           (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps))))))
         have qq1983 := Cash.Proof.both _ _ _ _ _ _ _ qq1976 (Cash.Proof.left1 _ _ _ _ _ qq1980 qq1981) qq1982
         have qq1984 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215) (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps))
         have qq1985 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215))
         have qq1986 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 128, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215))) (Cash.Proof.leaf ⟨0, 4096, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))
         have qq1987 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq1984 qq1985) qq1986
         have qq1988 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 192000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨0, 128, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 40000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ qq215)))
           (Cash.Proof.leaf ⟨0, 4096, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 160000, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps)))
         have qq1989 := @Cash.Proof.cLeaf ℝ qq6 qq1730 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
         have qq1990 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps))
         have qq1991 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))
         have qq1992 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1989 qq1990) qq1991
         have qq1993 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg
           (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps))))
           (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)
         have qq1994 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))
         have qq1995 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq1992 qq1993) qq1994
         have qq1996 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq58) 1 Cash.Proof.eps) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
         have qq1997 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
         have qq1998 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
         have qq1999 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1996 qq1997) qq1998
         have qq2000 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨12800000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨51200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq109) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨80000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨320000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps)))) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨20000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
           ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps)))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps))))
         have qq2001 := Cash.Proof.both _ _ _ _ _ _ _ qq1995 qq1999 qq2000
         have qq2002 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq1987 qq1988) qq2001 (@Cash.Proof.aj ℝ _ _ _)
         have qq2003 := Cash.Proof.both _ _ _ _ _ _ _ qq1983 qq2002 (@Cash.Proof.aj ℝ _ _ _)
         have qq2004 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ qq1863 qq1975 qq2003
         have qq2005 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))
         have qq2006 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨0, 10000, 0⟩ qq416)
         have qq2007 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))
         have qq2008 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2005 qq2006) qq2007
         have qq2009 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps))
         have qq2010 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps))
         have qq2011 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 547206009595177582129920000, 17856⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 800000000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq93) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 10000, 0⟩ qq416)) (Cash.Proof.leaf ⟨0, 5120000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 25600000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2560000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 1024, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq38) 1 Cash.Proof.eps)))
         have qq2012 := Cash.Proof.both _ _ _ _ _ _ _ qq2008 (Cash.Proof.right0 _ _ _ _ _ qq2009 qq2010) qq2011
         have qq2013 := @Cash.Proof.aLeaf ℝ qq6 qq316 (⟨0, 5120000, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 5280000, 0⟩) rfl
         have qq2014 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5280000, 0⟩ qq316)
         have qq2015 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5280000, 0⟩ qq316))
         have qq2016 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2013 qq2014) qq2015
         have qq2017 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf
           ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5280000, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps))
           (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 640000, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq64) 1 Cash.Proof.eps))))
         have qq2018 := @Cash.Proof.ajs ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps))
         have qq2019 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps))) (Cash.Proof.leaf
           ⟨0, 1000000000000, 0⟩ qq213)
         have qq2020 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Real.log qq3) 1 Cash.Proof.eps)))
           (Cash.Proof.leaf ⟨0, 1000000000000, 0⟩ qq213)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨0, 51200000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf
           ⟨0, 256, 0⟩ qq1062) (Cash.Proof.leaf ⟨0, 102400000000, 0⟩ qq1080)) (Cash.Proof.leaf ⟨0, 5280000, 0⟩ qq316))) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 3⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 32000000000000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨0, 640000, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps)))))
         have qq2021 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2018 qq2019) (Cash.Proof.right0 _ _ _ _ _ qq2016 qq2017) qq2020
         have qq2022 := Cash.Proof.both _ _ _ _ _ _ _ qq2012 qq2021 (@Cash.Proof.aj ℝ _ _ _)
         have qq2023 := @Cash.Proof.aLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨789451397025344000000000000, 0, 17856⟩) (⟨0, 192000000000000, 0⟩)
           (⟨789451393596800000000000000, 0, 17856⟩) rfl
         have qq2024 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq28) 1 Cash.Proof.eps) (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
         have qq2025 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨789451393596800000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
         have qq2026 := Cash.Proof.both _ _ _ _ _ _ _ qq2023 qq2024 qq2025
         have qq2027 := @Cash.Proof.aLeaf ℝ qq6 qq215 (⟨78400000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) (⟨27200000000, 0, 0⟩) rfl
         have qq2028 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq55) 1 Cash.Proof.eps) (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
         have qq2029 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨27200000000, 0, 0⟩ qq215)
         have qq2030 := Cash.Proof.both _ _ _ _ _ _ _ qq2028 qq2027 qq2029
         have qq2031 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨789451393596800000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨27200000000, 0, 0⟩ qq215)
         have qq2032 := Cash.Proof.both _ _ _ _ _ _ _ qq2026 qq2030 qq2031
         have qq2033 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq44) 1 Cash.Proof.eps) (⟨4096, 0, 0⟩) (⟨0, 4096, 0⟩) rfl
         have qq2034 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
         have qq2035 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps))
         have qq2036 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2033 qq2034) qq2035
         have qq2037 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨789451393596800000000000000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf
           ⟨27200000000, 0, 0⟩ qq215)) (Cash.Proof.node (Cash.Proof.leaf ⟨1280000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨102400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps)))
         have qq2038 := Cash.Proof.both _ _ _ _ _ _ _ qq2032 qq2036 qq2037
         have qq2039 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq101) 1 Cash.Proof.eps) (⟨6400000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) rfl
         have qq2040 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)))
         have qq2041 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq60) 1 Cash.Proof.eps) (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
         have qq2042 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps)))
         have qq2043 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩
           (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11))
         have qq2044 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2041 qq2042) qq2043
         have qq2045 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨10000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨409600000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps)))
           (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨1552, 0, 0⟩ qq430) (Cash.Proof.leaf ⟨5120000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨25600000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq107) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)))
         have qq2046 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ qq2039 qq2040) qq2044 qq2045
         have qq2047 := Cash.Proof.both _ _ _ _ _ _ _ qq2038 qq2046 (@Cash.Proof.aj ℝ _ _ _)
         have qq2048 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq50 1250 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
         have qq2049 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)
         have qq2050 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq62) 1 Cash.Proof.eps) (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) rfl
         have qq2051 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)
         have qq2052 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2048 qq2049) qq2050 qq2051
         have qq2053 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)
         have qq2054 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006)
         have qq2055 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ qq2052 qq2053) qq2054
         have qq2056 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq103) 1 Cash.Proof.eps) (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
         have qq2057 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq109) 1 Cash.Proof.eps) (⟨0, 51200000000, 0⟩) (⟨51200000000, 0, 0⟩) rfl
         have qq2058 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps))
         have qq2059 := Cash.Proof.both _ _ _ _ _ _ _ qq2056 (Cash.Proof.right0 _ _ _ _ _ qq2057 qq2058) qq2058
         have qq2060 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨16000000000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps)) (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨64, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq26) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1024, 0, 0⟩ qq784)) (Cash.Proof.leaf ⟨512, 0, 0⟩ qq1006))
         have qq2061 := Cash.Proof.both _ _ _ _ _ _ _ qq2059 qq2055 qq2060
         have qq2062 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq53) 1 Cash.Proof.eps) (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
         have qq2063 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq2064 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))
         have qq2065 := Cash.Proof.right1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ qq2062 qq2063) qq2064
         have qq2066 := @Cash.Proof.aj ℝ qq6 (Cash.Proof.node (Cash.Proof.leaf ⟨4, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 1⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩
           (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps))) (Cash.Proof.node (Cash.Proof.leaf ⟨400000000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ (Cash.Proof.pre
           (Cash.L.Lg qq99) 1 Cash.Proof.eps)))
         have qq2067 := Cash.Proof.both _ _ _ _ _ _ _ qq2061 (Cash.Proof.right0 _ _ _ _ _ qq2065 qq2066) (@Cash.Proof.aj ℝ _ _ _)
         have qq2068 := Cash.Proof.both _ _ _ _ _ _ _ qq2047 qq2067 (@Cash.Proof.aj ℝ _ _ _)
         have qq2069 := Cash.Proof.both _ _ _ _ _ _ _ qq2022 qq2068 (@Cash.Proof.aj ℝ _ _ _)
         have qq2070 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq1624 qq2004 qq2069
         have qq2071 := @Cash.Proof.cLeaf ℝ qq6 qq416 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
         have qq2072 := @Cash.Proof.cLeaf ℝ qq6 Cash.Proof.eps (⟨547206009595177582129920000, 0, 17856⟩) (⟨0, 547206009595177582129920000, 17856⟩) rfl
         have qq2073 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq93) 1 Cash.Proof.eps) (⟨800000000, 0, 0⟩) (⟨0, 800000000, 0⟩) rfl
         have qq2074 := Cash.Proof.both _ _ _ _ _ _ _ qq2072 qq2073 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2075 := Cash.Proof.both _ _ _ _ _ _ _ qq2074 qq2071 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2076 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq74) 1 Cash.Proof.eps) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
         have qq2077 := Cash.Proof.both _ _ _ _ _ _ _ qq2075 qq2076 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2078 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq105) 1 Cash.Proof.eps) (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) rfl
         have qq2079 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq68) 1 Cash.Proof.eps) (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
         have qq2080 := Cash.Proof.both _ _ _ _ _ _ _ qq2078 qq2079 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2081 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq38) 1 Cash.Proof.eps) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
         have qq2082 := Cash.Proof.both _ _ _ _ _ _ _ qq2080 qq2081 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2083 := Cash.Proof.both _ _ _ _ _ _ _ qq2077 qq2082 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2084 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq111) 1 Cash.Proof.eps) (⟨51200000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) rfl
         have qq2085 := @Cash.Proof.cLeaf ℝ qq6 qq316 (⟨5280000, 0, 0⟩) (⟨0, 5280000, 0⟩) rfl
         have qq2086 := @Cash.Proof.cLeaf ℝ qq6 qq1062 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
         have qq2087 := @Cash.Proof.cLeaf ℝ qq6 qq1080 (⟨102400000000, 0, 0⟩) (⟨0, 102400000000, 0⟩) rfl
         have qq2088 := Cash.Proof.both _ _ _ _ _ _ _ qq2086 qq2087 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2089 := Cash.Proof.both _ _ _ _ _ _ _ qq2088 qq2085 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2090 := Cash.Proof.both _ _ _ _ _ _ _ qq2084 qq2089 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2091 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 4 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
         have qq2092 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨32000000000000, 0, 0⟩) (⟨0, 32000000000000, 0⟩) rfl
         have qq2093 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq64) 1 Cash.Proof.eps) (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
         have qq2094 := Cash.Proof.both _ _ _ _ _ _ _ qq2092 qq2093 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2095 := @Cash.Proof.azr ℝ qq6 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq10)
         have qq2096 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq2091 qq1152) qq2094 qq2095
         have qq2097 := Cash.Proof.both _ _ _ _ _ _ _ qq2090 qq2096 qq1152
         have qq2098 := @Cash.Proof.cLeaf ℝ qq6 qq213 (⟨1000000000000, 0, 0⟩) (⟨0, 1000000000000, 0⟩) rfl
         have qq2099 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq20) 1 Cash.Proof.eps) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
         have qq2100 := Cash.Proof.both _ _ _ _ _ _ _ qq2099 qq1568 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2101 := Cash.Proof.both _ _ _ _ _ _ _ qq2100 qq2098 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2102 := Cash.Proof.both _ _ _ _ _ _ _ qq2101 qq2097 qq1152
         have qq2103 := Cash.Proof.both _ _ _ _ _ _ _ qq2083 qq2102 qq1152
         have qq2104 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq51) 1 Cash.Proof.eps) (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
         have qq2105 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq119) 1 Cash.Proof.eps) (⟨0, 409600000000, 0⟩) (⟨409600000000, 0, 0⟩) rfl
         have qq2106 := Cash.Proof.both _ _ _ _ _ _ _ qq2104 qq2105 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2107 := @Cash.Proof.cLeaf ℝ qq6 qq430 (⟨0, 1552, 0⟩) (⟨1552, 0, 0⟩) rfl
         have qq2108 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq72) 1 Cash.Proof.eps) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
         have qq2109 := Cash.Proof.both _ _ _ _ _ _ _ qq2107 qq2108 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2110 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq107) 1 Cash.Proof.eps) (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
         have qq2111 := @Cash.Proof.azl ℝ qq6 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq11)
         have qq2112 := Cash.Proof.both _ _ _ _ _ _ _ qq2109 (Cash.Proof.right0 _ _ _ _ _ qq2110 qq2111) qq2111
         have qq2113 := Cash.Proof.both _ _ _ _ _ _ _ qq2106 qq2112 qq2111
         have qq2114 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 789451393596800000000000000, 17856⟩) (⟨789451393596800000000000000, 0, 17856⟩) rfl
         have qq2115 := @Cash.Proof.cLeaf ℝ qq6 qq215 (⟨0, 27200000000, 0⟩) (⟨27200000000, 0, 0⟩) rfl
         have qq2116 := Cash.Proof.both _ _ _ _ _ _ _ qq2114 qq2115 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2117 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq66) 1 Cash.Proof.eps) (⟨0, 1280000, 0⟩) (⟨1280000, 0, 0⟩) rfl
         have qq2118 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq113) 1 Cash.Proof.eps) (⟨0, 102400000000, 0⟩) (⟨102400000000, 0, 0⟩) rfl
         have qq2119 := Cash.Proof.both _ _ _ _ _ _ _ qq2117 qq2118 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2120 := Cash.Proof.both _ _ _ _ _ _ _ qq2116 qq2119 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2121 := Cash.Proof.both _ _ _ _ _ _ _ qq2120 qq2113 qq2111
         have qq2122 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq131) 1 Cash.Proof.eps) (⟨0, 16000000000000, 0⟩) (⟨16000000000000, 0, 0⟩) rfl
         have qq2123 := @Cash.Proof.cLeaf ℝ qq6 qq1006 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
         have qq2124 := @Cash.Proof.cLeaf ℝ qq6 qq784 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
         have qq2125 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq26) 1 Cash.Proof.eps) (⟨0, 64, 0⟩) (⟨64, 0, 0⟩) rfl
         have qq2126 := Cash.Proof.both _ _ _ _ _ _ _ qq2125 qq2124 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2127 := Cash.Proof.both _ _ _ _ _ _ _ qq2126 qq2123 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2128 := Cash.Proof.both _ _ _ _ _ _ _ qq2122 qq2127 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2129 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq16) 1 Cash.Proof.eps) (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
         have qq2130 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq3 2 Cash.Proof.eps))) 1 Cash.Proof.eps) (⟨0, 1, 1⟩) (⟨1, 0, 1⟩) rfl
         have qq2131 := Cash.Proof.both _ _ _ _ _ _ _ qq2129 qq2130 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2132 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq91) 1 Cash.Proof.eps) (⟨0, 400000000, 0⟩) (⟨400000000, 0, 0⟩) rfl
         have qq2133 := @Cash.Proof.cLeaf ℝ qq6 (Cash.Proof.pre (Cash.L.Lg qq99) 1 Cash.Proof.eps) (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) rfl
         have qq2134 := Cash.Proof.both _ _ _ _ _ _ _ qq2132 qq2133 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2135 := Cash.Proof.both _ _ _ _ _ _ _ qq2131 qq2134 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2136 := Cash.Proof.both _ _ _ _ _ _ _ qq2128 qq2135 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)
         have qq2137 := Cash.Proof.both _ _ _ _ _ _ _ qq2121 qq2136 (@Cash.Proof.azr ℝ _ _)
         have qq2138 := Cash.Proof.both _ _ _ _ _ _ _ qq2103 qq2137 (@Cash.Proof.aj ℝ _ _ _)
         have qq2141 := fun (qq1 : ¬1 + qq3 ^ 8 ≤ 2) => have qq621 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq620 (@Cash.Proof.negLE ℝ _ _ _ qq1) :); have qq627 := (Cash.L.negD _ _ 2 qq626 (Cash.L.negD _ _ 1 qq624
           (Cash.L.packD _ _ qq621)) :); have qq632 := (fun (qq605 : Cash.L.D qq606 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ qq628 (@Cash.L.linkOne ℝ qq6 Cash.L.Rules.realLaw) (Cash.Proof.left0 _ _ _ _ _ qq622 qq629)
           (@Cash.Proof.azr ℝ qq6 qq606) _ 1 1 _ qq630 qq148 qq627 qq605 (@Eq.refl Bool true) :); have qq633 := (@Cash.L.unpackD ℝ qq6 qq606 Cash.Proof.Kind.gt (Cash.L.refute _ _ qq632) :); have qq636 := (Cash.Proof.hmul _ _ _ _ _ qq633
           (@Cash.Proof.hpos ℝ qq6 (⟨1, 0, 7⟩) rfl) qq635 :); have qq637 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ qq596 qq604) qq636 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _)
           (@Cash.Proof.aj ℝ _ _ _)) :); have qq723 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq637 qq716 (Cash.Proof.both _ _ _ _ _ _ _ qq720 qq721 qq722) :);
           have qq830 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ qq723 qq811 (Cash.Proof.both _ _ _ _ _ _ _ qq822 qq828 qq829) :); have qq848 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq583 qq830
           (Cash.Proof.both _ _ _ _ _ _ _ qq841 qq846 qq847) :); have qq1314 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq848 qq1258 qq1313 :);
           have qq2139 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ qq1314 qq2070 qq2138 :); have qq2140 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ qq532 qq2139 (@Cash.Proof.both ℝ _ _ qq531 _ _ _ _ _
           (@Cash.Proof.cLeaf ℝ _ qq10 _ _ (@Eq.refl Bool true)) qq1570 (@Cash.Proof.azl ℝ qq6 Cash.Proof.z)) :); (Cash.Proof.hfalse qq2140 :)
         exact Classical.byContradiction qq2141)) t.valid.delta_pos.le⟩
  change p none + q none = 1 at u
  rwa [← u,add_sub_cancel_right] at j

set_option maxHeartbeats 4000000 in
/-- Hear wave at input depth, paying for mismatch with mic depth. -/
lemma wave_fee (h : t.Tune _ f) (ha : Gate t.stock a) (d e : ℝ) (τ : (t.lab r).Trace) :
    τ.May (tap (t.wave w a f) d) (tap f d + tap w.sym e) (|d-e| * t.leak) := by
  let c := d - |d-e| *(2*t.delta)
  have eq : ∀ q ∈ Set.Icc (0:ℝ) (2*t.delta), c ≤ d*(1-q) + e*q := by
    intro q hq
    dsimp [c]
    linarith only [mul_le_mul (le_abs_self (d-e)) hq.2 hq.1 (abs_nonneg _)]
  have low : c ≤ d := by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                          let q3 := t.toEnv
                          let q4 := |d - e| * (2 * Env.delta q3)
                          let q5 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
                          have q6 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) (And.left (@Cash.Rules.abs_rule ℝ q5 (d - e)))
                          let q8 := q3.s
                          let q9 := Cash.Proof.pre q8 20 Cash.Proof.eps
                          have q10 := And.right (And.right (And.right (Dial.geo t.toDial)))
                          have q11 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) (And.right (And.right (And.right q10)))
                          have q17 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q8 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q8) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _))
                            (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo t.toDial)))
                          have q19 := fun (q16 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 1 1
                            (@Cash.Proof.epsL ℝ _ _)) rfl) 1 1 _ (Cash.L.packD _ _ q17) (Cash.L.packD _ _ q17) q16 rfl
                          have q21 := fun (q15 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 2 2
                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q19) (Cash.L.refute _ _ q19) q15 rfl
                          have q23 := fun (q14 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 5 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 4 1
                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ 1 _ (Cash.L.refute _ _ q21) (Cash.L.packD _ _ q17) q14 rfl
                          have q25 := fun (q13 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q8 10 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 5 5
                            (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q23) (Cash.L.refute _ _ q23) q13 rfl
                          have q27 := fun (q12 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q9) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q9 _ _ _ (@Cash.Proof.preB ℝ _ q8 _ _ _ 10 10 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
                            (Cash.L.refute _ _ q25) (Cash.L.refute _ _ q25) q12 rfl
                          have q29 := fun (q7 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q3.eps 1 q9)) 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q9 _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ q9 q9 1
                            (@Cash.Proof.epsL ℝ _ q9)) rfl) 1 _ _ (Cash.L.packD _ _ q11) (Cash.L.refute _ _ q27) q7 rfl
                          have q30 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q5 q8)
                          have q31 := Cash.Proof.preB q8 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q32 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q31 rfl
                          have q33 := Cash.Proof.preB q8 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q34 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q33 rfl
                          have q35 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q30 q32) q34
                          have q36 := Cash.Proof.preB q8 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q37 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q36 rfl
                          have q38 := Cash.Proof.powSucc _ _ _ _ _ q35 (@Cash.Proof.normAtom ℝ q5 q8) q37
                          have q39 := Cash.Proof.preB q8 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q40 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q39 rfl
                          have q41 := Cash.Proof.preB q8 _ _ _ 10 10 (@Cash.Proof.epsL ℝ q5 Cash.Proof.eps)
                          have q42 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q41 rfl
                          have q43 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q38 q40) q42
                          have q44 := Cash.Proof.preL q3.eps _ _ _ 1 (@Cash.Proof.epsL ℝ q5 q9)
                          have q45 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q44 rfl
                          have q46 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 q3.eps) q43 q45
                          have q47 := @Cash.Proof.epsL ℝ q5 (Cash.Proof.pre q3.eps 1 q9)
                          have q48 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q47 (@Eq.refl Bool true)
                          have q49 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q5 2) q46 q48
                          have q50 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL (|d - e|) _ _ _ 1 q47) (@Eq.refl Bool true)
                          have q51 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 (|d - e|)) q49 q50
                          have q52 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |d - e| 1 (Cash.Proof.pre q3.eps 1 q9)) (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
                          have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q5 d) (Cash.Proof.normNeg q4 _ _ q51 q52) (@Cash.Proof.ajs ℝ _ _ _)
                          have q54 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre d 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
                          have q55 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q5 d) q54
                          have q56 := Cash.Proof.normSub _ _ _ _ _ q53 q55 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ q54 (@Cash.Proof.azr ℝ _ _))
                          have q58 := @Cash.Proof.cLeaf ℝ q5 (Cash.Proof.pre |d - e| 1 (Cash.Proof.pre q3.eps 1 q9)) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
                          have q59 := @Cash.Proof.epsR ℝ q5 (Cash.Proof.pre |d - e| 1 (Cash.Proof.pre q3.eps 1 q9))
                          have q60 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) q59 (@Eq.refl Bool true)
                          have q63 := fun (q1 : ¬d - q4 ≤ d) => have q57 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q56 (@Cash.Proof.negLE ℝ _ _ d q1) :); have q61 := (Cash.L.posScaleD _ _ _ 2 (@Cash.Proof.hpos ℝ q5
                            (⟨1, 0, 1⟩) rfl) q60 (Cash.L.negD _ _ 1 q58 (Cash.L.packD _ _ q57)) :); (Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preL ℝ _ _ _ _ _ 1 (@Cash.Proof.epsL ℝ _ _)) rfl) 5 _ _
                                                                                                       (Cash.L.packD _ _ q6) (Cash.L.refute _ _ q29) q61 rfl :)
                          exact Classical.byContradiction q63)
  refine (((h.wave (a := a) w).cheap.climb τ low).trans (may ?_)).mono ?_
  · simp only [tap,Realm.has_add,Realm.has_tap]
    exact fun _ m => wave_thrust w h ha eq m.1 m.2
  · rw [show d - c = |d-e| *(2*t.delta) by dsimp [c]; ring]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := |d - e|
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := t.toDial
     let q5 := q4.toEnv
     let q6 := q2 * (2 * Env.delta q5)
     let q7 := Shape.vol (Stage.S t.toStage r)
     let q9 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
     let q10 := q4.I
     let q11 : ℝ := Nat.cast q10.G
     let q12 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 2 Cash.Proof.eps)
     let q13 := Cash.Proof.pre (Cash.L.Lg q12) 1 Cash.Proof.eps
     let q14 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
     let q15 := Cash.Proof.pre q7 1 Cash.Proof.eps
     let q16 := Cash.Proof.leaf ⟨1, 0, 0⟩ q15
     let q17 := Cash.Proof.pre (Cash.L.Lg q16) 1 Cash.Proof.eps
     let q18 := Cash.Proof.node q14 (Cash.Proof.leaf ⟨0, 1, 0⟩ q17)
     let q20 := q5.s
     have q21 := @Cash.Proof.preL ℝ _ q20 Cash.Proof.eps q15 q15 20 (@Cash.Proof.epsL ℝ q9 q15)
     let q22 := q5.eps
     let q23 := Cash.Proof.pre q20 20 Cash.Proof.eps
     have q24 := @Cash.Proof.preL ℝ _ q22 q23 q15 (Cash.Proof.pre q20 20 q15) 1 q21
     have q25 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q24) rfl
     let q27 := Cash.Proof.pre q22 1 q23
     let q28 := Cash.Proof.pre q2 1 q27
     let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ q28
     let q31 := Cash.Proof.pre q2 1 (Cash.Proof.pre q22 1 (Cash.Proof.pre q20 20 q15))
     let q32 := Cash.Proof.leaf ⟨1, 0, 0⟩ q31
     let q34 := Inv.Scale.H q10
     let q35 := Cash.Proof.pre q34 1 q27
     let q36 := Cash.Proof.pre q2 1 q35
     let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ q36
     have q38 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q35)
     have q39 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q38 rfl
     have q40 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q2 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q2) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (And.left (@Cash.Rules.abs_rule ℝ q9 (d - e)))
     let q42 := Cash.Proof.leaf ⟨1, 0, 0⟩ q35
     let q44 := Cash.Proof.pre q34 1 Cash.Proof.eps
     let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ q44
     let q46 := q4.n
     have q47 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normAtom ℝ _ _) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
       (@Cash.Rules.natNonneg ℝ q9 q46)
     have q48 := And.right (And.right (And.right (And.right (Dial.pay q4))))
     let q49 : ℝ := Cash.Proof.pre (Nat.cast q46) 1 Cash.Proof.eps
     have q50 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q51 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast q46)) q50
     have q52 := @Cash.Proof.ajs ℝ q9 q45 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49)
     have q53 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q34) q51 q52
     have q54 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q53 (And.left (And.right q48))
     have q55 := @Cash.Proof.cLeaf ℝ q9 q49 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q56 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     let q57 := Cash.Proof.leaf ⟨1, 0, 0⟩ q49
     have q58 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) q45 q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) Cash.Proof.z Cash.Proof.z Cash.Proof.z q55 q56 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q59 := @Cash.Proof.cLeaf ℝ q9 q44 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q60 := @Cash.Proof.left1 ℝ _ q57 (Cash.Proof.leaf ⟨0, 1, 0⟩ q44) q45 Cash.Proof.z q57 q59 (@Cash.Proof.azr ℝ q9 q57)
     let q61 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
     have q62 := @Cash.Proof.cLeaf ℝ q9 q61 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q63 := Cash.Proof.pre (Cash.L.Lg q57) 1 Cash.Proof.eps
     let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
     have q65 := Cash.Proof.left0 _ _ _ _ _ q62 (@Cash.Proof.azl ℝ q9 q64)
     have q66 := @Cash.Proof.cLeaf ℝ q9 q61 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q67 := @Cash.Proof.cLeaf ℝ q9 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ q61
     let q69 := Cash.Proof.leaf ⟨0, 1, 0⟩ q63
     let q70 := Cash.Proof.leaf ⟨0, 1, 0⟩ q61
     have q71 := @Cash.Proof.both ℝ _ q68 q69 q70 q64 Cash.Proof.z Cash.Proof.z Cash.Proof.z q66 q67 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q72 := Cash.Proof.node q68 q69
     have q74 := fun (q43 : Cash.L.D q45 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q45) q60 q65 5 _ 6 7 (Cash.L.packD _ _ q47) q43
       (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q54)) (Cash.L.negD _ _ _ q71 (@Cash.L.topD ℝ q9 q72)) (@Eq.refl Bool true)
     let q76 := Cash.Proof.leaf ⟨1, 0, 0⟩ q27
     have q77 := And.right (And.right (And.right (And.right (Dial.geo q4))))
     have q78 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q22 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q22) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.right (And.right q77))
     have q84 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q20 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q20) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
       (@Cash.Proof.azr ℝ _ _)) (And.left (And.right (Dial.geo q4)))
     have q85 := Cash.Proof.preB q20 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q86 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q85 rfl
     have q88 := fun (q83 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q20 2 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q86 1 1 _ (Cash.L.packD _ _ q84) (Cash.L.packD _ _ q84) q83 (@Eq.refl Bool true)
     have q89 := Cash.Proof.preB q20 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q90 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q89 rfl
     have q92 := fun (q82 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q20 4 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q90 _ _ _ (Cash.L.refute _ _ q88) (Cash.L.refute _ _ q88) q82 (@Eq.refl Bool true)
     have q93 := Cash.Proof.preB q20 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q94 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q93 rfl
     have q96 := fun (q81 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q20 5 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q94 _ 1 _ (Cash.L.refute _ _ q92) (Cash.L.packD _ _ q84) q81 (@Eq.refl Bool true)
     have q97 := Cash.Proof.preB q20 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q98 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q97 rfl
     have q100 := fun (q80 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q20 10 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q98 _ _ _ (Cash.L.refute _ _ q96) (Cash.L.refute _ _ q96) q80 (@Eq.refl Bool true)
     have q101 := Cash.Proof.preB q20 _ _ _ 10 10 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q101 rfl
     have q104 := fun (q79 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩ q23) 6) => Cash.L.Product.conflict _ _ _ q102 _ _ _ (Cash.L.refute _ _ q100) (Cash.L.refute _ _ q100) q79 (@Eq.refl Bool true)
     have q105 := Cash.Proof.preL q22 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q23)
     have q106 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q105 rfl
     have q108 := fun (q75 : Cash.L.D q76 6) => Cash.L.Product.conflict _ _ _ q106 1 _ _ (Cash.L.packD _ _ q78) (Cash.L.refute _ _ q104) q75 (@Eq.refl Bool true)
     have q110 := fun (q41 : Cash.L.D q42 2) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ q27 q35 _ _ _ (@Cash.Proof.preL ℝ _ q34 _ q27 q27 1 (@Cash.Proof.epsL ℝ _ q27)) rfl) _ _ _ (Cash.L.refute _ _ q74)
       (Cash.L.refute _ _ q108) q41 rfl
     have q112 := fun (q33 : Cash.L.D q37 2) => Cash.L.Product.conflict _ _ _ q39 5 _ _ (Cash.L.packD _ _ q40) (Cash.L.refute _ _ q110) q33 rfl
     have q113 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ q20 1 _ _ (@Cash.Proof.normPowOne ℝ _ q20 _ (@Cash.Proof.normAtom ℝ _ q20)) q86) q90
     have q114 := Cash.Proof.powSucc _ _ _ _ _ q113 (@Cash.Proof.normAtom ℝ q9 q20) q94
     have q115 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q114 q98) q102
     have q116 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q22) q115 q106
     have q117 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 q27) rfl
     have q118 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ q9 2) q116 q117
     have q119 := Cash.Proof.preL q2 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q27)
     have q120 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) q119 rfl
     have q121 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q118 q120
     have q122 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (Cash.Proof.preL q2 _ _ _ 1 q24) rfl
     let q123 := Cash.Proof.leaf ⟨2, 0, 0⟩ q28
     let q124 := Cash.Proof.leaf ⟨2, 0, 0⟩ q31
     have q125 := @Cash.Proof.normMul ℝ _ q6 q7 q123 q16 q124 q121 (@Cash.Proof.normAtom ℝ q9 q7) q122
     have q126 := Cash.Proof.normAdd _ _ _ _ _ q125 (@Cash.Proof.normZero ℝ q9) (@Cash.Proof.azr ℝ q9 q124)
     have q127 := Cash.Proof.preL q34 _ _ _ 1 (@Cash.Proof.epsL ℝ q9 q27)
     have q128 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q127 rfl
     have q129 := @Cash.Proof.normMul ℝ _ q34 (q22 * q20 ^ 20) q45 q76 q42 (@Cash.Proof.normAtom ℝ q9 q34) q116 q128
     have q130 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) q129 q39
     have q131 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q132 := @Cash.Proof.normNeg ℝ _ (q2 * (q34 * Env.delta q5)) q37 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q130 q131
     have q133 := Cash.Proof.normSub _ _ _ _ _ q126 q132 (@Cash.Proof.aj ℝ _ q124 _)
     have q135 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q31) rfl
     have q136 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q36) (@Eq.refl Bool true)
     have q137 := @Cash.Proof.aj ℝ q9 q32 (Cash.Proof.leaf ⟨0, 1, 1⟩ q36)
     have q139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q31) rfl
     have q140 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q36) rfl
     have q141 := @Cash.Proof.aj ℝ q9 q124 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36)
     have q143 := @Cash.Proof.cLeaf ℝ q9 q36 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q144 := @Cash.Proof.left1 ℝ _ q124 (Cash.Proof.leaf ⟨0, 1, 0⟩ q36) q37 Cash.Proof.z q124 q143 (@Cash.Proof.azr ℝ q9 q124)
     let q145 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
     have q146 := @Cash.Proof.cLeaf ℝ q9 q145 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q147 := Cash.Proof.pre (Cash.L.Lg q124) 1 Cash.Proof.eps
     let q148 := Cash.Proof.leaf ⟨1, 0, 0⟩ q147
     have q149 := Cash.Proof.left0 _ _ _ _ _ q146 (@Cash.Proof.azl ℝ q9 q148)
     have q151 := @Cash.Proof.cLeaf ℝ q9 q145 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q152 := @Cash.Proof.cLeaf ℝ q9 q147 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q153 := Cash.Proof.both _ _ _ _ _ _ _ q151 q152 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q154 := Cash.Proof.leaf ⟨1, 0, 0⟩ q145
     let q155 := Cash.Proof.leaf ⟨0, 1, 0⟩ q147
     let q156 := Cash.Proof.node q154 q155
     have q162 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q119 rfl
     have q164 := fun (q161 : Cash.L.D q29 2) => Cash.L.Product.conflict _ _ _ q162 5 _ _ (Cash.L.packD _ _ q40) (Cash.L.refute _ _ q108) q161 rfl
     have q168 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q9 q11)
     have q169 := Cash.Proof.preB q11 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q169 rfl
     have q171 := @Cash.Proof.cLeaf ℝ q9 q15 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q172 := @Cash.Proof.normNeg ℝ _ q7 q16 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15) (@Cash.Proof.normAtom ℝ q9 q7) q171
     have q173 := @Cash.Proof.aj ℝ q9 q12 (Cash.Proof.leaf ⟨0, 1, 0⟩ q15)
     have q174 := Cash.Proof.normSub _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q168 q170) q172 q173
     have q175 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q174 (Stage.S_rate t.toStage r)
     have q179 := @Cash.Proof.hpos ℝ q9 (⟨100000000, 0, 69314718⟩) rfl
     have q180 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
     have q181 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q182 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
     have q183 := Cash.L.log2Upper _ _ q180 (Cash.Proof.left1 _ _ _ _ _ q181 q182)
     have q184 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q185 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q186 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q185 rfl
     have q187 := Cash.Proof.mulL _ _ _ _ _ _ q184 q186 (@Cash.Proof.aj ℝ _ _ _)
     have q188 := Cash.L.posScaleD _ _ _ 1 q179 q187 (Cash.L.packD _ _ q183)
     have q189 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q188
     have q190 := @Cash.Proof.hpos ℝ q9 (⟨390861427601769957604940872473, 0, 127549999999⟩) rfl
     have q191 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨390861427601769957604940872473, 0, 127549999999⟩) (⟨390861427601769957604940872473, 0, 127549999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q192 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨390861427601769957604940872473, 0, 127549999999⟩) (⟨0, 11277876711922325115534, 2550⟩) q185 rfl
     have q193 := Cash.Proof.mulL _ _ _ _ _ _ q191 q192 (@Cash.Proof.aj ℝ _ _ _)
     let q194 : ℝ := Nat.cast q4.N
     let q195 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 5000 Cash.Proof.eps)
     let q196 := Cash.Proof.pre q194 10000 Cash.Proof.eps
     let q197 := Cash.Proof.leaf ⟨1, 0, 0⟩ q196
     have q198 := Cash.Proof.preB q194 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q199 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q198 rfl
     let q200 := Cash.Proof.pre (Cash.L.Lg q195) 1 Cash.Proof.eps
     have q201 := @Cash.Proof.aLeaf ℝ q9 q200 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q202 := @Cash.Proof.cLeaf ℝ q9 q200 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q203 := Cash.Proof.pre (Cash.L.Lg q197) 1 Cash.Proof.eps
     let q204 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
     have q205 := Cash.Proof.left1 _ _ _ _ _ q202 (@Cash.Proof.azr ℝ q9 q204)
     have q206 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q195) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q197) q199 q201 q205
     let q207 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 312 Cash.Proof.eps)
     let q208 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 624 Cash.Proof.eps)
     have q209 := Cash.Proof.preB q194 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q209 rfl
     let q211 := Cash.Proof.pre (Cash.L.Lg q207) 1 Cash.Proof.eps
     have q212 := @Cash.Proof.aLeaf ℝ q9 q211 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q213 := @Cash.Proof.cLeaf ℝ q9 q211 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q214 := Cash.Proof.pre (Cash.L.Lg q208) 1 Cash.Proof.eps
     let q215 := Cash.Proof.leaf ⟨1, 0, 0⟩ q214
     have q216 := Cash.Proof.left1 _ _ _ _ _ q213 (@Cash.Proof.azr ℝ q9 q215)
     have q217 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q207) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q208) q210 q212 q216
     have q218 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q214) (@Eq.refl Bool true)
     have q219 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨16, 0, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q9 q211) (@Eq.refl Bool true)
     let q220 := Cash.Proof.leaf ⟨0, 32, 0⟩ q211
     have q221 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨16, 0, 0⟩ q214) q220
     have q222 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q217)) (Cash.Proof.mulL _ _ _ _ _ _ q218 q219 q221)
     let q223 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 2500 Cash.Proof.eps)
     have q224 := Cash.Proof.preB q194 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q224 rfl
     let q226 := Cash.Proof.pre (Cash.L.Lg q223) 1 Cash.Proof.eps
     have q227 := @Cash.Proof.aLeaf ℝ q9 q226 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q228 := @Cash.Proof.cLeaf ℝ q9 q226 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q229 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q200)
     have q230 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q223) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q195) q225 q227 (Cash.Proof.left1 _ _ _ _ _ q228 q229)
     have q231 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q200) (@Eq.refl Bool true)
     have q232 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q9 q226) (@Eq.refl Bool true)
     let q233 := Cash.Proof.leaf ⟨2, 0, 0⟩ q200
     let q234 := Cash.Proof.leaf ⟨0, 4, 0⟩ q226
     have q235 := Cash.Proof.mulL _ _ _ _ _ _ q231 q232 (@Cash.Proof.aj ℝ q9 q233 q234)
     have q236 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q230)) q235
     have q237 := Cash.Proof.hadd _ _ _ _ _ q222 q236 (@Cash.Proof.both ℝ _ _ q220 q233 q234 _ _ _ (@Cash.Proof.aj ℝ _ _ q233) (@Cash.Proof.ajs ℝ _ q220 q234) (@Cash.Proof.aj ℝ _ _ _))
     let q238 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 625 Cash.Proof.eps)
     let q239 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 1250 Cash.Proof.eps)
     have q240 := Cash.Proof.preB q194 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q240 rfl
     let q242 := Cash.Proof.pre (Cash.L.Lg q238) 1 Cash.Proof.eps
     have q243 := @Cash.Proof.aLeaf ℝ q9 q242 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q244 := @Cash.Proof.cLeaf ℝ q9 q242 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q245 := Cash.Proof.pre (Cash.L.Lg q239) 1 Cash.Proof.eps
     let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q245
     have q247 := Cash.Proof.left1 _ _ _ _ _ q244 (@Cash.Proof.azr ℝ q9 q246)
     have q248 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q238) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q239) q241 q243 q247
     have q249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q245) (@Eq.refl Bool true)
     have q250 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨8, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q9 q242) (@Eq.refl Bool true)
     let q251 := Cash.Proof.leaf ⟨8, 0, 0⟩ q245
     have q252 := @Cash.Proof.aj ℝ q9 q251 (Cash.Proof.leaf ⟨0, 16, 0⟩ q242)
     have q253 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q248)) (Cash.Proof.mulL _ _ _ _ _ _ q249 q250 q252)
     have q254 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q237 q253 (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q251 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q251) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q256 := Cash.Proof.pre q194 1 Cash.Proof.eps
     let q257 := Cash.Proof.leaf ⟨1, 0, 0⟩ q256
     let q258 := Cash.Proof.pre (Cash.L.Lg q257) 1 Cash.Proof.eps
     let q259 := Cash.Proof.leaf ⟨1, 0, 0⟩ q258
     let q260 := Cash.Proof.node (Cash.Proof.node q215 (Cash.Proof.leaf ⟨0, 1, 0⟩ q242)) q259
     have q261 := Cash.Proof.preB q194 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q262 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
     have q263 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q264 := @Cash.Proof.cLeaf ℝ q9 q214 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q265 := Cash.Proof.leaf ⟨1, 0, 0⟩ q242
     have q266 := Cash.Proof.left0 _ _ _ _ _ q264 (@Cash.Proof.azl ℝ q9 q265)
     have q267 := Cash.Proof.both _ _ _ _ _ _ _ q266 q263 (@Cash.Proof.azr ℝ q9 q265)
     have q268 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q208) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q238) q262
       (@Cash.Proof.aj ℝ q9 q215 q259) q267
     let q273 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 156 Cash.Proof.eps)
     let q275 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 78 Cash.Proof.eps)
     let q277 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 39 Cash.Proof.eps)
     let q279 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 38 Cash.Proof.eps)
     let q281 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 19 Cash.Proof.eps)
     let q283 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 18 Cash.Proof.eps)
     let q285 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 9 Cash.Proof.eps)
     let q287 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 8 Cash.Proof.eps)
     let q289 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 4 Cash.Proof.eps)
     let q291 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q194 2 Cash.Proof.eps)
     let q294 := Cash.Proof.pre q11 10000 Cash.Proof.eps
     let q295 := Cash.Proof.leaf ⟨1, 0, 0⟩ q294
     let q297 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 5000 Cash.Proof.eps)
     let q299 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 2500 Cash.Proof.eps)
     let q301 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 1250 Cash.Proof.eps)
     let q303 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 625 Cash.Proof.eps)
     let q305 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 624 Cash.Proof.eps)
     let q307 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 312 Cash.Proof.eps)
     let q309 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 156 Cash.Proof.eps)
     let q311 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 78 Cash.Proof.eps)
     let q313 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 39 Cash.Proof.eps)
     let q315 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 38 Cash.Proof.eps)
     let q317 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 19 Cash.Proof.eps)
     let q319 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 18 Cash.Proof.eps)
     let q321 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 9 Cash.Proof.eps)
     let q323 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 8 Cash.Proof.eps)
     let q325 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q11 4 Cash.Proof.eps)
     let q328 := Cash.Proof.pre q11 1 Cash.Proof.eps
     let q329 := Cash.Proof.leaf ⟨1, 0, 0⟩ q328
     let q331 := q10.L
     let q332 := Cash.Proof.pre q331 32 Cash.Proof.eps
     let q333 := Cash.Proof.leaf ⟨1, 0, 0⟩ q332
     let q335 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q331 16 Cash.Proof.eps)
     let q337 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q331 8 Cash.Proof.eps)
     let q339 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q331 4 Cash.Proof.eps)
     let q341 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q331 2 Cash.Proof.eps)
     let q343 := Cash.Proof.pre q331 1 Cash.Proof.eps
     let q344 := Cash.Proof.leaf ⟨1, 0, 0⟩ q343
     have q345 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q346 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
     have q347 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q348 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
     have q349 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q350 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q351 := Cash.L.assemble _ _ _ _ _ _ q180 q180 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q349 q350
     have q352 := Cash.L.assemble _ _ _ _ _ _ q351 q180 (@Cash.Proof.hpos ℝ q9 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q347 q348
     have q353 := Cash.L.assemble _ _ _ _ _ _ q352 q352 (@Cash.Proof.hpos ℝ q9 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨8, 0, 0⟩) rfl) q345 q346
     have q354 := @Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
     have q355 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q356 := Cash.L.assemble _ _ _ _ _ _ q353 q354 (@Cash.Proof.hpos ℝ q9 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨15625, 0, 0⟩) rfl) q355 (@Cash.Proof.ajs ℝ _ _ _)
     have q357 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
     have q358 := Cash.Proof.left0 _ _ _ _ _ q357 (@Cash.Proof.azl ℝ q9 q344)
     have q359 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q360 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 0⟩) rfl)
     have q361 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1000000, 0, 0⟩) rfl) q359 q360
     have q362 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
     have q363 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q9 1000000) q362
     have q364 := @Cash.Proof.ajs ℝ q9 q344 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
     have q365 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q331) q363 q364
     have q366 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q365 (And.left (Dial.pay q4))
     have q367 := @Cash.Proof.cLeaf ℝ q9 q343 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q368 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q344 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q343) Cash.Proof.z Cash.Proof.z Cash.Proof.z q357 q367
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q369 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q370 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q9 q343) (@Eq.refl Bool true)
     have q371 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q343)
     have q372 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q369 q370 q371) (Cash.L.negD _ _ 5 q368 (Cash.L.packD _ _ q366))
     have q373 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q374 := @Cash.Proof.cLeaf ℝ q9 q343 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
     have q375 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q343) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
       ⟨1, 0, 999999⟩ q343) Cash.Proof.z Cash.Proof.z Cash.Proof.z q373 q374 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q376 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q377 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q343) rfl
     have q378 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q344
     have q379 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q343) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q344 (Cash.Proof.node
       (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q344) q376 q377 q378
     have q380 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q9 (⟨1000000, 0, 0⟩) rfl) q379 (Cash.L.negD _ _ _ q375 q372)
     have q381 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q382 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q383 := Cash.Proof.pre (Cash.L.Lg q344) 1 Cash.Proof.eps
     let q384 := Cash.Proof.leaf ⟨1, 0, 0⟩ q383
     have q385 := Cash.Proof.left1 _ _ _ _ _ q382 (@Cash.Proof.azr ℝ q9 q384)
     have q386 := Cash.Proof.both _ _ _ _ _ _ _ q385 q381 (@Cash.Proof.azr ℝ q9 q384)
     let q387 := Cash.Proof.node (Cash.Proof.node q384 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q389 := fun (q342 : Cash.L.D q344 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q344) q356 q358 q386 _ _ _ _ q342 q361 q380 (@Cash.L.topD ℝ q9 q387) (@Eq.refl Bool true)
     have q390 := Cash.Proof.preB q331 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q391 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q390 rfl
     have q393 := fun (q340 : Cash.L.D q341 6) => Cash.L.Product.conflict _ _ _ q391 _ _ _ (Cash.L.refute _ _ q389) (Cash.L.refute _ _ q389) q340 (@Eq.refl Bool true)
     have q394 := Cash.Proof.preB q331 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q395 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q394 rfl
     have q397 := fun (q338 : Cash.L.D q339 6) => Cash.L.Product.conflict _ _ _ q395 _ _ _ (Cash.L.refute _ _ q393) (Cash.L.refute _ _ q393) q338 (@Eq.refl Bool true)
     have q398 := Cash.Proof.preB q331 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q399 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q398 rfl
     have q401 := fun (q336 : Cash.L.D q337 6) => Cash.L.Product.conflict _ _ _ q399 _ _ _ (Cash.L.refute _ _ q397) (Cash.L.refute _ _ q397) q336 (@Eq.refl Bool true)
     have q402 := Cash.Proof.preB q331 _ _ _ 8 8 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q403 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q402 rfl
     have q405 := fun (q334 : Cash.L.D q335 6) => Cash.L.Product.conflict _ _ _ q403 _ _ _ (Cash.L.refute _ _ q401) (Cash.L.refute _ _ q401) q334 (@Eq.refl Bool true)
     have q406 := Cash.Proof.preB q331 _ _ _ 16 16 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q407 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q406 rfl
     have q409 := fun (q330 : Cash.L.D q333 6) => Cash.L.Product.conflict _ _ _ q407 _ _ _ (Cash.L.refute _ _ q405) (Cash.L.refute _ _ q405) q330 (@Eq.refl Bool true)
     have q410 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q9 q331)
     have q411 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q410 q391) q395
     have q412 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q411 q399) q403
     have q413 := @Cash.Proof.cLeaf ℝ q9 q332 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q414 := @Cash.Proof.normNeg ℝ _ (q331 ^ 32) q333 (Cash.Proof.leaf ⟨0, 1, 0⟩ q332) (Cash.Proof.powDouble _ _ _ _ q412 q407) q413
     have q415 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q11) q414 (@Cash.Proof.ajs ℝ _ q329 _)
     have q416 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q415 (And.left (And.right (Dial.pay q4)))
     have q417 := @Cash.Proof.cLeaf ℝ q9 q332 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q418 := @Cash.Proof.cLeaf ℝ q9 q328 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q419 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q332) q329 q333 (Cash.Proof.leaf ⟨0, 1, 0⟩ q328) Cash.Proof.z Cash.Proof.z Cash.Proof.z q417 q418 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q420 := @Cash.Proof.cLeaf ℝ q9 q328 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q421 := @Cash.Proof.left1 ℝ _ q333 (Cash.Proof.leaf ⟨0, 1, 0⟩ q328) q329 Cash.Proof.z q333 q420 (@Cash.Proof.azr ℝ q9 q333)
     let q422 := Cash.Proof.pre (Cash.L.Lg q329) 1 Cash.Proof.eps
     have q423 := @Cash.Proof.cLeaf ℝ q9 q422 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q424 := Cash.Proof.pre (Cash.L.Lg q333) 1 Cash.Proof.eps
     let q425 := Cash.Proof.leaf ⟨1, 0, 0⟩ q424
     have q426 := Cash.Proof.left0 _ _ _ _ _ q423 (@Cash.Proof.azl ℝ q9 q425)
     have q427 := @Cash.Proof.cLeaf ℝ q9 q422 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q428 := @Cash.Proof.cLeaf ℝ q9 q424 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q429 := Cash.Proof.leaf ⟨1, 0, 0⟩ q422
     have q430 := @Cash.Proof.both ℝ _ q429 (Cash.Proof.leaf ⟨0, 1, 0⟩ q424) (Cash.Proof.leaf ⟨0, 1, 0⟩ q422) q425 Cash.Proof.z Cash.Proof.z Cash.Proof.z q427 q428 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q431 := Cash.Proof.node q429 (Cash.Proof.leaf ⟨0, 1, 0⟩ q424)
     have q433 := fun (q327 : Cash.L.D q329 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q333) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) q421 q426 _ _ 6 7 (Cash.L.refute _ _ q409) q327
       (Cash.L.negD _ _ 5 q419 (Cash.L.packD _ _ q416)) (Cash.L.negD _ _ _ q430 (@Cash.L.topD ℝ q9 q431)) (@Eq.refl Bool true)
     have q435 := fun (q326 : Cash.L.D q12 6) => Cash.L.Product.conflict _ _ _ q170 _ _ _ (Cash.L.refute _ _ q433) (Cash.L.refute _ _ q433) q326 rfl
     have q436 := Cash.Proof.preB q11 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q437 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q436 rfl
     have q439 := fun (q324 : Cash.L.D q325 6) => Cash.L.Product.conflict _ _ _ q437 _ _ _ (Cash.L.refute _ _ q435) (Cash.L.refute _ _ q435) q324 (@Eq.refl Bool true)
     have q440 := Cash.Proof.preB q11 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q441 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q440 rfl
     have q443 := fun (q322 : Cash.L.D q323 6) => Cash.L.Product.conflict _ _ _ q441 _ _ _ (Cash.L.refute _ _ q439) (Cash.L.refute _ _ q439) q322 (@Eq.refl Bool true)
     have q444 := Cash.Proof.preB q11 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q445 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q444 rfl
     have q447 := fun (q320 : Cash.L.D q321 6) => Cash.L.Product.conflict _ _ _ q445 _ _ _ (Cash.L.refute _ _ q443) (Cash.L.refute _ _ q433) q320 (@Eq.refl Bool true)
     have q448 := Cash.Proof.preB q11 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q449 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q448 rfl
     have q451 := fun (q318 : Cash.L.D q319 6) => Cash.L.Product.conflict _ _ _ q449 _ _ _ (Cash.L.refute _ _ q447) (Cash.L.refute _ _ q447) q318 (@Eq.refl Bool true)
     have q452 := Cash.Proof.preB q11 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q453 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q452 rfl
     have q455 := fun (q316 : Cash.L.D q317 6) => Cash.L.Product.conflict _ _ _ q453 _ _ _ (Cash.L.refute _ _ q451) (Cash.L.refute _ _ q433) q316 (@Eq.refl Bool true)
     have q456 := Cash.Proof.preB q11 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q456 rfl
     have q459 := fun (q314 : Cash.L.D q315 6) => Cash.L.Product.conflict _ _ _ q457 _ _ _ (Cash.L.refute _ _ q455) (Cash.L.refute _ _ q455) q314 (@Eq.refl Bool true)
     have q460 := Cash.Proof.preB q11 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q461 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q460 rfl
     have q463 := fun (q312 : Cash.L.D q313 6) => Cash.L.Product.conflict _ _ _ q461 _ _ _ (Cash.L.refute _ _ q459) (Cash.L.refute _ _ q433) q312 (@Eq.refl Bool true)
     have q464 := Cash.Proof.preB q11 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q464 rfl
     have q467 := fun (q310 : Cash.L.D q311 6) => Cash.L.Product.conflict _ _ _ q465 _ _ _ (Cash.L.refute _ _ q463) (Cash.L.refute _ _ q463) q310 (@Eq.refl Bool true)
     have q468 := Cash.Proof.preB q11 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q469 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q468 rfl
     have q471 := fun (q308 : Cash.L.D q309 6) => Cash.L.Product.conflict _ _ _ q469 _ _ _ (Cash.L.refute _ _ q467) (Cash.L.refute _ _ q467) q308 (@Eq.refl Bool true)
     have q472 := Cash.Proof.preB q11 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q473 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q472 rfl
     have q475 := fun (q306 : Cash.L.D q307 6) => Cash.L.Product.conflict _ _ _ q473 _ _ _ (Cash.L.refute _ _ q471) (Cash.L.refute _ _ q471) q306 (@Eq.refl Bool true)
     have q476 := Cash.Proof.preB q11 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q477 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q476 rfl
     have q479 := fun (q304 : Cash.L.D q305 6) => Cash.L.Product.conflict _ _ _ q477 _ _ _ (Cash.L.refute _ _ q475) (Cash.L.refute _ _ q475) q304 (@Eq.refl Bool true)
     have q480 := Cash.Proof.preB q11 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q481 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q480 rfl
     have q483 := fun (q302 : Cash.L.D q303 6) => Cash.L.Product.conflict _ _ _ q481 _ _ _ (Cash.L.refute _ _ q479) (Cash.L.refute _ _ q433) q302 (@Eq.refl Bool true)
     have q484 := Cash.Proof.preB q11 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q485 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q484 rfl
     have q487 := fun (q300 : Cash.L.D q301 6) => Cash.L.Product.conflict _ _ _ q485 _ _ _ (Cash.L.refute _ _ q483) (Cash.L.refute _ _ q483) q300 (@Eq.refl Bool true)
     have q488 := Cash.Proof.preB q11 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q489 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q488 rfl
     have q491 := fun (q298 : Cash.L.D q299 6) => Cash.L.Product.conflict _ _ _ q489 _ _ _ (Cash.L.refute _ _ q487) (Cash.L.refute _ _ q487) q298 (@Eq.refl Bool true)
     have q492 := Cash.Proof.preB q11 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q493 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q492 rfl
     have q495 := fun (q296 : Cash.L.D q297 6) => Cash.L.Product.conflict _ _ _ q493 _ _ _ (Cash.L.refute _ _ q491) (Cash.L.refute _ _ q491) q296 (@Eq.refl Bool true)
     have q496 := Cash.Proof.preB q11 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q497 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q496 rfl
     have q499 := fun (q293 : Cash.L.D q295 6) => Cash.L.Product.conflict _ _ _ q497 _ _ _ (Cash.L.refute _ _ q495) (Cash.L.refute _ _ q495) q293 (@Eq.refl Bool true)
     have q500 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q168 q170) q437
     have q501 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q500 q441) (@Cash.Proof.normAtom ℝ q9 q11) q445
     have q502 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q501 q449) (@Cash.Proof.normAtom ℝ q9 q11) q453
     have q503 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q502 q457) (@Cash.Proof.normAtom ℝ q9 q11) q461
     have q504 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q503 q465) q469
     have q505 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q504 q473) q477
     have q506 := Cash.Proof.powSucc _ _ _ _ _ q505 (@Cash.Proof.normAtom ℝ q9 q11) q481
     have q507 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q506 q485) q489
     have q508 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q507 q493) q497
     have q509 := @Cash.Proof.cLeaf ℝ q9 q294 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q510 := @Cash.Proof.normNeg ℝ _ (q11 ^ 10000) q295 (Cash.Proof.leaf ⟨0, 1, 0⟩ q294) q508 q509
     have q511 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 q194) q510 (@Cash.Proof.ajs ℝ _ q257 _)
     have q512 := And.left (And.right (And.right (And.right (Dial.pay q4))))
     have q513 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q511 q512
     have q514 := @Cash.Proof.cLeaf ℝ q9 q294 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q515 := @Cash.Proof.cLeaf ℝ q9 q256 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q516 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q294) q257 q295 (Cash.Proof.leaf ⟨0, 1, 0⟩ q256) Cash.Proof.z Cash.Proof.z Cash.Proof.z q514 q515 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q517 := @Cash.Proof.cLeaf ℝ q9 q256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q518 := @Cash.Proof.both ℝ _ q295 (Cash.Proof.leaf ⟨0, 1, 0⟩ q256) (Cash.Proof.leaf ⟨0, 1, 0⟩ q294) q257 Cash.Proof.z Cash.Proof.z Cash.Proof.z q509 q517 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q519 := Cash.L.negD _ _ 6 q518 (Cash.L.negD _ _ 5 q516 (Cash.L.packD _ _ q513))
     have q520 := Cash.Proof.left0 _ _ _ _ _ q514 (@Cash.Proof.azl ℝ q9 q257)
     let q521 := Cash.Proof.pre (Cash.L.Lg q295) 1 Cash.Proof.eps
     have q522 := @Cash.Proof.cLeaf ℝ q9 q521 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q523 := Cash.Proof.left1 _ _ _ _ _ q522 (@Cash.Proof.azr ℝ q9 q259)
     let q524 := Cash.Proof.node q259 (Cash.Proof.leaf ⟨0, 1, 0⟩ q521)
     have q526 := fun (q292 : Cash.L.D q257 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q295) q520 q523 _ _ 5 _ q292 (Cash.L.refute _ _ q499) q519
       (@Cash.L.topD ℝ q9 q524) (@Eq.refl Bool true)
     have q527 := Cash.Proof.preB q194 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q528 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q527 rfl
     have q530 := fun (q290 : Cash.L.D q291 6) => Cash.L.Product.conflict _ _ _ q528 _ _ _ (Cash.L.refute _ _ q526) (Cash.L.refute _ _ q526) q290 (@Eq.refl Bool true)
     have q531 := Cash.Proof.preB q194 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q532 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q531 rfl
     have q534 := fun (q288 : Cash.L.D q289 6) => Cash.L.Product.conflict _ _ _ q532 _ _ _ (Cash.L.refute _ _ q530) (Cash.L.refute _ _ q530) q288 (@Eq.refl Bool true)
     have q535 := Cash.Proof.preB q194 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q536 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q535 rfl
     have q538 := fun (q286 : Cash.L.D q287 6) => Cash.L.Product.conflict _ _ _ q536 _ _ _ (Cash.L.refute _ _ q534) (Cash.L.refute _ _ q534) q286 (@Eq.refl Bool true)
     have q539 := Cash.Proof.preB q194 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q540 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q539 rfl
     have q542 := fun (q284 : Cash.L.D q285 6) => Cash.L.Product.conflict _ _ _ q540 _ _ _ (Cash.L.refute _ _ q538) (Cash.L.refute _ _ q526) q284 (@Eq.refl Bool true)
     have q543 := Cash.Proof.preB q194 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q544 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q543 rfl
     have q546 := fun (q282 : Cash.L.D q283 6) => Cash.L.Product.conflict _ _ _ q544 _ _ _ (Cash.L.refute _ _ q542) (Cash.L.refute _ _ q542) q282 (@Eq.refl Bool true)
     have q547 := Cash.Proof.preB q194 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q548 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q547 rfl
     have q550 := fun (q280 : Cash.L.D q281 6) => Cash.L.Product.conflict _ _ _ q548 _ _ _ (Cash.L.refute _ _ q546) (Cash.L.refute _ _ q526) q280 (@Eq.refl Bool true)
     have q551 := Cash.Proof.preB q194 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q551 rfl
     have q554 := fun (q278 : Cash.L.D q279 6) => Cash.L.Product.conflict _ _ _ q552 _ _ _ (Cash.L.refute _ _ q550) (Cash.L.refute _ _ q550) q278 (@Eq.refl Bool true)
     have q555 := Cash.Proof.preB q194 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q556 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q555 rfl
     have q558 := fun (q276 : Cash.L.D q277 6) => Cash.L.Product.conflict _ _ _ q556 _ _ _ (Cash.L.refute _ _ q554) (Cash.L.refute _ _ q526) q276 (@Eq.refl Bool true)
     have q559 := Cash.Proof.preB q194 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q560 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q559 rfl
     have q562 := fun (q274 : Cash.L.D q275 6) => Cash.L.Product.conflict _ _ _ q560 _ _ _ (Cash.L.refute _ _ q558) (Cash.L.refute _ _ q558) q274 (@Eq.refl Bool true)
     have q563 := Cash.Proof.preB q194 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q564 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q563 rfl
     have q566 := fun (q272 : Cash.L.D q273 6) => Cash.L.Product.conflict _ _ _ q564 _ _ _ (Cash.L.refute _ _ q562) (Cash.L.refute _ _ q562) q272 (@Eq.refl Bool true)
     have q567 := Cash.Proof.preB q194 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q567 rfl
     have q570 := fun (q271 : Cash.L.D q207 6) => Cash.L.Product.conflict _ _ _ q568 _ _ _ (Cash.L.refute _ _ q566) (Cash.L.refute _ _ q566) q271 (@Eq.refl Bool true)
     have q572 := fun (q270 : Cash.L.D q208 6) => Cash.L.Product.conflict _ _ _ q210 _ _ _ (Cash.L.refute _ _ q570) (Cash.L.refute _ _ q570) q270 rfl
     have q574 := fun (q269 : Cash.L.D q238 6) => Cash.L.Product.conflict _ _ _ q262 _ _ _ (Cash.L.refute _ _ q572) (Cash.L.refute _ _ q526) q269 rfl
     have q575 := @Cash.L.weaken ℝ _ q238 1 3 rfl (Cash.L.refute _ _ q574)
     have q576 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q577 := @Cash.Proof.cLeaf ℝ q9 q214 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q578 := @Cash.Proof.cLeaf ℝ q9 q242 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q579 := @Cash.Proof.both ℝ _ q215 (Cash.Proof.leaf ⟨0, 1, 0⟩ q242) (Cash.Proof.leaf ⟨0, 1, 0⟩ q214) q265 Cash.Proof.z Cash.Proof.z Cash.Proof.z q577 q578 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q580 := Cash.Proof.both _ _ _ _ _ _ _ q579 q576 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q582 := fun (q255 : Cash.L.D q260 3) => Cash.L.orClash _ _ _ _ q268 q575 (Cash.L.negD _ _ _ q580 q255)
     have q583 := @Cash.L.unpackD ℝ q9 q260 Cash.Proof.Kind.eq (Cash.L.refute _ _ q582)
     have q584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) (@Eq.refl Bool true)
     have q585 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q9 q214) rfl
     have q586 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q242) rfl
     let q587 := Cash.Proof.leaf ⟨0, 16, 0⟩ q214
     let q588 := Cash.Proof.leaf ⟨16, 0, 0⟩ q242
     have q589 := Cash.Proof.mulL _ _ _ _ _ _ q585 q586 (@Cash.Proof.aj ℝ q9 q587 q588)
     let q590 := Cash.Proof.leaf ⟨0, 16, 0⟩ q258
     have q591 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q587 q588) q590
     have q592 := Cash.Proof.heqMul _ _ _ q583 (Cash.Proof.mulL _ _ _ _ _ _ q589 q584 q591)
     have q593 := @Cash.Proof.cLeaf ℝ q9 q242 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
     have q594 := @Cash.Proof.cLeaf ℝ q9 q214 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
     have q595 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨16, 0, 0⟩ q214) q233 q587 Cash.Proof.z q233 q594 (@Cash.Proof.azl ℝ q9 q233)
     have q596 := Cash.Proof.left0 _ _ _ _ _ q595 (@Cash.Proof.aj ℝ q9 q233 q251)
     let q597 := Cash.Proof.node q233 q251
     have q598 := Cash.Proof.both _ _ _ _ _ _ _ q596 q593 (@Cash.Proof.azr ℝ q9 q597)
     have q599 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q587 q588) q590 (Cash.Proof.node (Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨16, 0, 0⟩ q214) q233) q251) (Cash.Proof.leaf ⟨0, 16, 0⟩ q242)) q597
       (Cash.Proof.node q597 q590) q598 (@Cash.Proof.aj ℝ q9 q597 q590)
     let q600 := Cash.Proof.node q234 q220
     have q601 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q597 q590) q600
     have q602 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q254 q592 (Cash.Proof.left0 _ _ _ _ _ q599 q601)
     have q603 := @Cash.Proof.right0 ℝ _ q233 q251 (Cash.Proof.leaf ⟨0, 2, 0⟩ q200) Cash.Proof.z q251 q202 (@Cash.Proof.azl ℝ q9 q251)
     have q604 := Cash.Proof.left1 _ _ _ _ _ q603 (@Cash.Proof.aj ℝ q9 q204 q251)
     let q605 := Cash.Proof.node q204 q251
     have q606 := Cash.Proof.right0 _ _ _ _ _ q604 (@Cash.Proof.aj ℝ q9 q605 q590)
     have q607 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q605 q590) q600
     have q608 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q206)) q602 (Cash.Proof.right0 _ _ _ _ _ q606 q607)
     have q609 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q189 q190 q193) q608 (@Cash.Proof.both ℝ _ _ _ _ q600 _ _ _ (@Cash.Proof.right0 ℝ _ q605 q590 _ _ _ (@Cash.Proof.aj ℝ _ _ q605)
       (@Cash.Proof.aj ℝ _ _ q590)) (@Cash.Proof.right0 ℝ _ q234 q220 _ _ _ (@Cash.Proof.ajs ℝ _ _ q234) (@Cash.Proof.aj ℝ _ _ q220)) (@Cash.Proof.aj ℝ _ _ _))
     let q611 := Cash.Proof.leaf ⟨2, 0, 0⟩ q27
     let q612 := Cash.Proof.pre (Cash.L.Lg q611) 1 Cash.Proof.eps
     let q613 := Cash.Proof.leaf ⟨1, 0, 0⟩ q612
     let q614 := Cash.Proof.pre (Cash.L.Lg q76) 1 Cash.Proof.eps
     let q615 := Cash.Proof.leaf ⟨0, 1, 0⟩ q614
     let q616 := Cash.Proof.node (Cash.Proof.node q613 q615) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q617 := Cash.Proof.leaf ⟨1, 0, 0⟩ q614
     have q618 := @Cash.Proof.ajs ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q617
     have q619 := @Cash.Proof.cLeaf ℝ q9 q614 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q620 := Cash.Proof.left1 _ _ _ _ _ q619 (@Cash.Proof.azr ℝ q9 q613)
     have q621 := @Cash.Proof.both ℝ _ (Cash.Proof.node q613 q615) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q617 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre
       (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q613 Cash.Proof.z q613 q620 q181 (@Cash.Proof.azr ℝ q9 q613)
     have q622 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q180 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q76) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q611) q117 q618 q621
     have q623 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q27) rfl
     have q624 := @Cash.L.weaken ℝ _ q76 1 3 rfl (Cash.L.refute _ _ q108)
     have q625 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q623 q624
     have q626 := fun (q610 : Cash.L.D q616 3) => Cash.L.orClash _ _ _ _ q622 q625 q610
     have q627 := @Cash.L.unpackD ℝ q9 q616 Cash.Proof.Kind.eq (Cash.L.refute _ _ q626)
     have q628 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) q185 rfl
     have q629 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q612) (@Eq.refl Bool true)
     have q630 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q614) rfl
     let q631 := Cash.Proof.leaf ⟨0, 1, 0⟩ q612
     have q632 := Cash.Proof.mulL _ _ _ _ _ _ q629 q630 (@Cash.Proof.aj ℝ q9 q631 q617)
     have q633 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q631 q617) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q634 := Cash.Proof.heqMul _ _ _ q627 (Cash.Proof.mulL _ _ _ _ _ _ q632 q628 q633)
     have q637 := fun (q635 : Cash.L.D q387 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q344) q356 q358 q386 _ _ _ _ (@Cash.L.topD ℝ q9 q344) q361 q380 q635 rfl
     have q638 := @Cash.L.unpackD ℝ q9 q387 Cash.Proof.Kind.ge (Cash.L.refute _ _ q637)
     have q639 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨3199999936, 0, 0⟩) (⟨0, 19199999616, 0⟩) q185 rfl
     have q640 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999936, 0, 0⟩) (⟨3199999936, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q383) (@Eq.refl Bool true)
     have q641 := @Cash.Proof.epsR ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q642 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3199999936, 0, 0⟩) (⟨0, 3199999936, 0⟩) q641 (@Eq.refl Bool true)
     let q643 := Cash.Proof.leaf ⟨3199999936, 0, 0⟩ q383
     have q644 := @Cash.Proof.aj ℝ q9 q643 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q645 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q643 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 19199999616, 0⟩
       (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q646 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q640 q642 q644) q639 q645
     have q647 := Cash.Proof.hmul _ _ _ _ _ q638 (@Cash.Proof.hpos ℝ q9 (⟨3199999936, 0, 0⟩) rfl) q646
     let q649 := Cash.Proof.pre (Cash.L.Lg q317) 1 Cash.Proof.eps
     let q650 := Cash.Proof.leaf ⟨1, 0, 0⟩ q649
     let q651 := Cash.Proof.pre (Cash.L.Lg q319) 1 Cash.Proof.eps
     let q652 := Cash.Proof.node (Cash.Proof.node q650 (Cash.Proof.leaf ⟨0, 1, 0⟩ q422)) (Cash.Proof.leaf ⟨0, 1, 0⟩ q651)
     let q653 := Cash.Proof.leaf ⟨1, 0, 0⟩ q651
     have q654 := @Cash.Proof.cLeaf ℝ q9 q651 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q655 := Cash.Proof.left1 _ _ _ _ _ q423 (@Cash.Proof.azr ℝ q9 q650)
     have q656 := Cash.Proof.both _ _ _ _ _ _ _ q655 q654 (@Cash.Proof.azr ℝ q9 q650)
     have q657 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q319) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q317) q453
       (@Cash.Proof.ajs ℝ q9 q653 q429) q656
     have q658 := @Cash.L.weaken ℝ _ q317 1 3 rfl (Cash.L.refute _ _ q455)
     have q659 := fun (q648 : Cash.L.D q652 3) => Cash.L.orClash _ _ _ _ q657 q658 q648
     have q660 := @Cash.L.unpackD ℝ q9 q652 Cash.Proof.Kind.eq (Cash.L.refute _ _ q659)
     have q661 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q9 q651) (@Eq.refl Bool true)
     have q662 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q649) (@Eq.refl Bool true)
     have q663 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     let q664 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q649
     let q665 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q422
     have q666 := Cash.Proof.mulL _ _ _ _ _ _ q662 q663 (@Cash.Proof.aj ℝ q9 q664 q665)
     let q667 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q651
     have q668 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q664 q665) q667
     have q669 := Cash.Proof.heqMul _ _ _ q660 (Cash.Proof.mulL _ _ _ _ _ _ q666 q661 q668)
     let q670 := Cash.Proof.pre (Cash.L.Lg q299) 1 Cash.Proof.eps
     have q671 := @Cash.Proof.aLeaf ℝ q9 q670 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q672 := @Cash.Proof.cLeaf ℝ q9 q670 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q673 := Cash.Proof.pre (Cash.L.Lg q297) 1 Cash.Proof.eps
     let q674 := Cash.Proof.leaf ⟨1, 0, 0⟩ q673
     have q675 := Cash.Proof.left1 _ _ _ _ _ q672 (@Cash.Proof.azr ℝ q9 q674)
     have q676 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q299) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q297) q493 q671 q675
     have q677 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨20000, 0, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q673) (@Eq.refl Bool true)
     have q678 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨20000, 0, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ q9 q670) (@Eq.refl Bool true)
     let q679 := Cash.Proof.leaf ⟨20000, 0, 0⟩ q673
     let q680 := Cash.Proof.leaf ⟨0, 40000, 0⟩ q670
     have q681 := Cash.Proof.mulL _ _ _ _ _ _ q677 q678 (@Cash.Proof.aj ℝ q9 q679 q680)
     have q682 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q676)) q681
     have q683 := Cash.Proof.hadd _ _ _ _ _ q669 q682 (@Cash.Proof.both ℝ _ _ q667 q679 q680 _ _ _ (@Cash.Proof.left0 ℝ _ q664 q665 q679 _ _ (@Cash.Proof.aj ℝ _ q664 q679) (@Cash.Proof.aj ℝ _ _ q665)) (@Cash.Proof.ajs ℝ _ q667 q680)
       (@Cash.Proof.aj ℝ _ _ _))
     let q684 := Cash.Proof.node q664 q679
     let q685 := Cash.Proof.node q643 q684
     have q686 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q643 q684) (@Cash.Proof.aj ℝ q9 q685 q665)
     let q687 := Cash.Proof.node q680 q667
     have q688 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q687
     let q689 := Cash.Proof.node q685 q665
     let q690 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q687
     have q691 := Cash.Proof.both _ _ _ _ _ _ _ q686 q688 (@Cash.Proof.aj ℝ q9 q689 q690)
     have q692 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q689 q690) (Cash.Proof.leaf ⟨0, 19199999616, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q693 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q647 q683 (Cash.Proof.left0 _ _ _ _ _ q691 q692)
     have q694 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 19199999616, 0⟩) (⟨0, 19199999615, 0⟩) rfl
     let q695 := Cash.Proof.node q631 q685
     have q696 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q631 q685) (@Cash.Proof.aj ℝ q9 q695 q665)
     let q697 := Cash.Proof.node q617 q687
     have q698 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q697
     have q699 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q617 q687) q698
     let q700 := Cash.Proof.node q695 q665
     let q701 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q697
     have q702 := Cash.Proof.both _ _ _ _ _ _ _ q696 q699 (@Cash.Proof.aj ℝ q9 q700 q701)
     have q703 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q700 q701) (Cash.Proof.leaf ⟨0, 19199999615, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q704 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q634 q693 (Cash.Proof.both _ _ _ _ _ _ _ q702 q694 q703)
     have q707 := fun (q705 : Cash.L.D q431 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q333) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) q421 q426 _ _ 6 1 (Cash.L.refute _ _ q409)
       (@Cash.L.topD ℝ q9 q329) (Cash.L.negD _ _ 5 q419 (Cash.L.packD _ _ q416)) (@Cash.L.negD ℝ _ q431 _ 2 q430 q705) rfl
     have q708 := @Cash.L.unpackD ℝ q9 q431 Cash.Proof.Kind.ge (Cash.L.refute _ _ q707)
     have q709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999998, 0, 0⟩) (⟨99999998, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q710 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨99999998, 0, 0⟩) (⟨0, 99999998, 0⟩) (@Cash.Proof.epsR ℝ q9 q424) (@Eq.refl Bool true)
     let q711 := Cash.Proof.leaf ⟨0, 99999998, 0⟩ q424
     have q712 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨99999998, 0, 0⟩ q422) q711
     have q713 := Cash.Proof.hmul _ _ _ _ _ q708 (@Cash.Proof.hpos ℝ q9 (⟨99999998, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q709 q710 q712)
     have q714 := @Cash.Proof.aLeaf ℝ q9 q422 (⟨0, 5120000, 0⟩) (⟨99999998, 0, 0⟩) (⟨94879998, 0, 0⟩) rfl
     let q715 := Cash.Proof.leaf ⟨94879998, 0, 0⟩ q422
     have q716 := Cash.Proof.left1 _ _ _ _ _ q714 (@Cash.Proof.aj ℝ q9 q695 q715)
     have q717 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q711
     let q718 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q711
     have q719 := Cash.Proof.left0 _ _ _ _ _ q717 (@Cash.Proof.aj ℝ q9 q718 q697)
     let q720 := Cash.Proof.node q695 q715
     let q721 := Cash.Proof.node q718 q697
     have q722 := Cash.Proof.both _ _ _ _ _ _ _ q716 q719 (@Cash.Proof.aj ℝ q9 q720 q721)
     have q723 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q720 q721) (Cash.Proof.leaf ⟨0, 19199999615, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q724 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.ge _ _ _ q704 q713 (Cash.Proof.left0 _ _ _ _ _ q722 q723)
     let q725 := Cash.Proof.node (Cash.Proof.leaf ⟨390861427601769957604940872473, 0, 127549999999⟩ Cash.Proof.eps) q605
     let q726 := Cash.Proof.node q711 q590
     have q727 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q726
     have q728 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q590 q711) q727
     let q729 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 3199999936, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q726
     have q730 := Cash.Proof.right0 _ _ _ _ _ q728 (@Cash.Proof.aj ℝ q9 q729 q697)
     let q731 := Cash.Proof.node q725 q720
     let q732 := Cash.Proof.node q729 q697
     have q733 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q725 q720) q730 (@Cash.Proof.aj ℝ q9 q731 q732)
     have q734 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 11277876711922325115534, 2550⟩) (⟨0, 19199999615, 0⟩) (⟨0, 11277876760901524133399, 2550⟩) rfl
     have q735 := @Cash.Proof.aj ℝ q9 q234 (Cash.Proof.leaf ⟨0, 11277876760901524133399, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     let q736 := Cash.Proof.node q234 (Cash.Proof.leaf ⟨0, 11277876760901524133399, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q737 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q734 q735) (@Cash.Proof.aj ℝ q9 q736 q220)
     have q738 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q731 q732) (Cash.Proof.node q736 q220)
     have q739 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q609 q724 (Cash.Proof.both _ _ _ _ _ _ _ q733 q737 q738)
     let q740 := Cash.Proof.pre (Cash.L.Lg q341) 1 Cash.Proof.eps
     have q741 := @Cash.Proof.aLeaf ℝ q9 q740 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q742 := @Cash.Proof.cLeaf ℝ q9 q740 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q743 := Cash.Proof.pre (Cash.L.Lg q339) 1 Cash.Proof.eps
     let q744 := Cash.Proof.leaf ⟨1, 0, 0⟩ q743
     have q745 := Cash.Proof.left1 _ _ _ _ _ q742 (@Cash.Proof.azr ℝ q9 q744)
     have q746 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q341) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q339) q395 q741 q745
     have q747 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨799999984, 0, 0⟩) (⟨799999984, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q743) (@Eq.refl Bool true)
     have q748 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨799999984, 0, 0⟩) (⟨0, 1599999968, 0⟩) (@Cash.Proof.epsR ℝ q9 q740) (@Eq.refl Bool true)
     let q749 := Cash.Proof.leaf ⟨799999984, 0, 0⟩ q743
     let q750 := Cash.Proof.leaf ⟨0, 1599999968, 0⟩ q740
     have q751 := Cash.Proof.mulL _ _ _ _ _ _ q747 q748 (@Cash.Proof.aj ℝ q9 q749 q750)
     have q752 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q746)) q751
     let q753 := Cash.Proof.pre (Cash.L.Lg q277) 1 Cash.Proof.eps
     have q754 := @Cash.Proof.aLeaf ℝ q9 q753 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q755 := @Cash.Proof.cLeaf ℝ q9 q753 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q756 := Cash.Proof.pre (Cash.L.Lg q275) 1 Cash.Proof.eps
     let q757 := Cash.Proof.leaf ⟨1, 0, 0⟩ q756
     have q758 := Cash.Proof.left1 _ _ _ _ _ q755 (@Cash.Proof.azr ℝ q9 q757)
     have q759 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q277) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q275) q560 q754 q758
     have q760 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q756) (@Eq.refl Bool true)
     have q761 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q9 q753) (@Eq.refl Bool true)
     let q762 := Cash.Proof.leaf ⟨0, 256, 0⟩ q753
     have q763 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨128, 0, 0⟩ q756) q762
     have q764 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q759)) (Cash.Proof.mulL _ _ _ _ _ _ q760 q761 q763)
     have q765 := Cash.Proof.hadd _ _ _ _ _ q752 q764 (@Cash.Proof.right0 ℝ _ _ q762 _ _ _ (@Cash.Proof.left0 ℝ _ q749 q750 _ _ _ (@Cash.Proof.aj ℝ _ q749 _) (@Cash.Proof.aj ℝ _ _ q750)) (@Cash.Proof.aj ℝ _ _ q762))
     have q766 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q767 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q766 rfl
     have q768 := @Cash.Proof.epsL ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
     have q769 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q768 (@Eq.refl Bool true)
     have q770 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
     have q771 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q772 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q180 q354 (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q9 (⟨15625, 0, 0⟩) rfl) q767 q769 (Cash.Proof.left1 _ _ _ _ _ q770 q771) (@Eq.refl Bool true)
     have q773 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q185 rfl
     have q774 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q641 rfl
     have q775 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q776 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q774 q773 q775) (Cash.L.packD _ _ q772)
     have q777 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q776
     have q778 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨3199999936, 0, 0⟩) (⟨0, 113726169154048, 2550⟩) q185 rfl
     have q779 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3199999936, 0, 0⟩) (⟨3199999936, 0, 0⟩) q641 rfl
     have q780 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨3199999936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg
       (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q781 := Cash.Proof.hmul _ _ _ _ _ q777 (@Cash.Proof.hpos ℝ q9 (⟨3199999936, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q779 q778 q780)
     let q782 := Cash.Proof.pre (Cash.L.Lg q325) 1 Cash.Proof.eps
     have q783 := @Cash.Proof.aLeaf ℝ q9 q782 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q784 := @Cash.Proof.cLeaf ℝ q9 q782 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q785 := Cash.Proof.pre (Cash.L.Lg q323) 1 Cash.Proof.eps
     let q786 := Cash.Proof.leaf ⟨1, 0, 0⟩ q785
     have q787 := Cash.Proof.left1 _ _ _ _ _ q784 (@Cash.Proof.azr ℝ q9 q786)
     have q788 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q325) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q323) q441 q783 q787
     have q789 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q785) (@Eq.refl Bool true)
     have q790 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q9 q782) (@Eq.refl Bool true)
     let q791 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q785
     let q792 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q782
     have q793 := Cash.Proof.mulL _ _ _ _ _ _ q789 q790 (@Cash.Proof.aj ℝ q9 q791 q792)
     have q794 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q788)) q793
     have q795 := @Cash.Proof.aLeaf ℝ q9 q422 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q796 := @Cash.Proof.cLeaf ℝ q9 q422 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q797 := Cash.Proof.left0 _ _ _ _ _ q796 (@Cash.Proof.azl ℝ q9 q14)
     have q798 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q12) q170 q795 q797
     have q799 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q800 := Cash.Proof.both _ _ _ _ _ _ _ q796 q799 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q801 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q802 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
     have q803 := Cash.Proof.mulL _ _ _ _ _ _ q801 q802 (@Cash.Proof.aj ℝ _ q429 _)
     have q804 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q803 (Cash.L.negD _ _ 4 q800 (Cash.L.packD _ _ q798))
     have q805 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q429 (Cash.Proof.leaf ⟨0, 1, 1⟩ q13)) Cash.Proof.Kind.eq q804
     have q806 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 81919998, 0⟩) (⟨0, 81919998, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q807 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 81919998, 0⟩) (⟨40959999, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
     have q808 := Cash.Proof.mulL _ _ _ _ _ _ q806 q807 (@Cash.Proof.aj ℝ _ _ _)
     have q809 := @Cash.Proof.aLeaf ℝ q9 q756 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q810 := @Cash.Proof.cLeaf ℝ q9 q756 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q811 := Cash.Proof.pre (Cash.L.Lg q273) 1 Cash.Proof.eps
     let q812 := Cash.Proof.leaf ⟨1, 0, 0⟩ q811
     have q813 := Cash.Proof.left0 _ _ _ _ _ q810 (@Cash.Proof.azl ℝ q9 q812)
     have q814 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q275) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q273) q564 q809 q813
     have q815 := @Cash.Proof.cLeaf ℝ q9 q811 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q816 := Cash.Proof.both _ _ _ _ _ _ _ q810 q815 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q817 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q756) rfl
     have q818 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q811) rfl
     let q819 := Cash.Proof.leaf ⟨0, 1, 1⟩ q811
     have q820 := Cash.Proof.mulL _ _ _ _ _ _ q817 q818 (@Cash.Proof.aj ℝ q9 q757 q819)
     have q821 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q820 (Cash.L.negD _ _ 4 q816 (Cash.L.packD _ _ q814))
     have q822 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q757 q819) Cash.Proof.Kind.eq q821
     have q823 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 128, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q9 q756) rfl
     have q824 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 128, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q811) rfl
     let q825 := Cash.Proof.leaf ⟨0, 128, 0⟩ q756
     let q826 := Cash.Proof.leaf ⟨64, 0, 0⟩ q811
     have q827 := Cash.Proof.mulL _ _ _ _ _ _ q823 q824 (@Cash.Proof.aj ℝ q9 q825 q826)
     have q828 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q805 q808) (Cash.Proof.heqMul _ _ _ q822 q827) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q825 q826 _ _ _ (@Cash.Proof.aj ℝ _ _ q826)
       (@Cash.Proof.aj ℝ _ q825 _)) (@Cash.Proof.aj ℝ _ _ _))
     let q829 := Cash.Proof.node (Cash.Proof.leaf ⟨40959999, 0, 0⟩ q13) q826
     let q830 := Cash.Proof.node q791 q829
     have q831 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q791 q829) (@Cash.Proof.aj ℝ q9 q825 q830)
     let q832 := Cash.Proof.node q825 q830
     have q833 := Cash.Proof.left0 _ _ _ _ _ q831 (@Cash.Proof.aj ℝ q9 q832 q792)
     let q834 := Cash.Proof.leaf ⟨0, 81919998, 0⟩ q422
     have q835 := @Cash.Proof.aj ℝ q9 q834 (Cash.Proof.node q832 q792)
     have q836 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q794 q828 (Cash.Proof.right1 _ _ _ _ _ q833 q835)
     have q837 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨3199999936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q830
     let q838 := Cash.Proof.node (Cash.Proof.leaf ⟨3199999936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q830
     have q839 := Cash.Proof.right1 _ _ _ _ _ q837 (@Cash.Proof.aj ℝ q9 q825 q838)
     let q840 := Cash.Proof.node q825 q838
     have q841 := Cash.Proof.right0 _ _ _ _ _ q839 (@Cash.Proof.aj ℝ q9 q840 q792)
     let q842 := Cash.Proof.node q840 q792
     have q843 := Cash.Proof.right1 _ _ _ _ _ q841 (@Cash.Proof.aj ℝ q9 q834 q842)
     have q844 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q834 q842) (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q845 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q781 q836 (Cash.Proof.left0 _ _ _ _ _ q843 q844)
     have q846 := @Cash.Proof.cLeaf ℝ q9 q756 (⟨128, 0, 0⟩) (⟨0, 128, 0⟩) rfl
     have q847 := @Cash.Proof.left1 ℝ _ q749 (Cash.Proof.leaf ⟨128, 0, 0⟩ q756) q825 Cash.Proof.z q749 q846 (@Cash.Proof.azr ℝ q9 q749)
     have q848 := Cash.Proof.right0 _ _ _ _ _ q847 (@Cash.Proof.aj ℝ q9 q749 q838)
     let q849 := Cash.Proof.node q749 q838
     have q850 := Cash.Proof.left0 _ _ _ _ _ q848 (@Cash.Proof.aj ℝ q9 q849 q750)
     let q851 := Cash.Proof.node q849 q750
     have q852 := Cash.Proof.right0 _ _ _ _ _ q850 (@Cash.Proof.aj ℝ q9 q851 q792)
     let q853 := Cash.Proof.node q851 q792
     have q854 := Cash.Proof.right1 _ _ _ _ _ q852 (@Cash.Proof.aj ℝ q9 q834 q853)
     have q855 := @Cash.Proof.ajs ℝ q9 q762 (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q856 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q834 q853) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q762)
     have q857 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q765 q845 (Cash.Proof.both _ _ _ _ _ _ _ q854 q855 q856)
     let q858 := Cash.Proof.pre (Cash.L.Lg q335) 1 Cash.Proof.eps
     have q859 := @Cash.Proof.aLeaf ℝ q9 q858 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q860 := @Cash.Proof.cLeaf ℝ q9 q858 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q861 := @Cash.Proof.left1 ℝ _ q425 (Cash.Proof.leaf ⟨0, 2, 0⟩ q858) (Cash.Proof.leaf ⟨2, 0, 0⟩ q858) Cash.Proof.z q425 q860 (@Cash.Proof.azr ℝ q9 q425)
     have q862 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q335) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q333) q407 q859 q861
     have q863 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨99999998, 0, 0⟩) (⟨99999998, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q424) rfl
     have q864 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨99999998, 0, 0⟩) (⟨0, 199999996, 0⟩) (@Cash.Proof.epsR ℝ q9 q858) (@Eq.refl Bool true)
     let q865 := Cash.Proof.leaf ⟨99999998, 0, 0⟩ q424
     let q866 := Cash.Proof.leaf ⟨0, 199999996, 0⟩ q858
     have q867 := Cash.Proof.mulL _ _ _ _ _ _ q863 q864 (@Cash.Proof.aj ℝ q9 q865 q866)
     have q868 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q862)) q867
     have q871 := fun (q869 : Cash.L.D q524 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q295) q520 q523 _ _ 5 _ (@Cash.L.topD ℝ q9 q257)
       (Cash.L.refute _ _ q499) q519 q869 rfl
     have q872 := @Cash.L.unpackD ℝ q9 q524 Cash.Proof.Kind.ge (Cash.L.refute _ _ q871)
     have q873 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q874 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q9 q521) rfl
     let q875 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q258
     have q876 := @Cash.Proof.aj ℝ q9 q875 (Cash.Proof.leaf ⟨0, 10000, 0⟩ q521)
     have q877 := Cash.Proof.hmul _ _ _ _ _ q872 (@Cash.Proof.hpos ℝ q9 (⟨10000, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q873 q874 q876)
     have q878 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q868 q877 (@Cash.Proof.left0 ℝ _ q865 q866 _ _ _ (@Cash.Proof.right0 ℝ _ q875 _ q865 _ _ (@Cash.Proof.aj ℝ _ q865 q875) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ q866))
     have q879 := @Cash.Proof.aLeaf ℝ q9 q383 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q880 := @Cash.Proof.cLeaf ℝ q9 q383 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q881 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q740)
     have q882 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q344) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q341) q391 q879 (Cash.Proof.left0 _ _ _ _ _ q880 q881)
     have q883 := @Cash.Proof.cLeaf ℝ q9 q740 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q884 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q383) (Cash.Proof.leaf ⟨1, 0, 0⟩ q740) (Cash.Proof.leaf ⟨2, 0, 0⟩ q383) (Cash.Proof.leaf ⟨0, 1, 0⟩ q740) Cash.Proof.z Cash.Proof.z Cash.Proof.z q880 q883
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q885 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q383) rfl
     have q886 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q740) rfl
     let q887 := Cash.Proof.leaf ⟨0, 1, 1⟩ q740
     have q888 := Cash.Proof.mulL _ _ _ _ _ _ q885 q886 (@Cash.Proof.aj ℝ q9 q384 q887)
     have q889 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q888 (Cash.L.negD _ _ 4 q884 (Cash.L.packD _ _ q882))
     have q890 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q384 q887) Cash.Proof.Kind.eq q889
     have q891 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3199999936, 0⟩) (⟨0, 3199999936, 0⟩) (@Cash.Proof.epsR ℝ q9 q383) rfl
     have q892 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3199999936, 0⟩) (⟨1599999968, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q740) rfl
     let q893 := Cash.Proof.leaf ⟨0, 3199999936, 0⟩ q383
     let q894 := Cash.Proof.leaf ⟨1599999968, 0, 0⟩ q740
     have q895 := Cash.Proof.mulL _ _ _ _ _ _ q891 q892 (@Cash.Proof.aj ℝ q9 q893 q894)
     have q896 := @Cash.Proof.aLeaf ℝ q9 q673 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q897 := @Cash.Proof.cLeaf ℝ q9 q673 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q898 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q521)
     have q899 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q297) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q295) q497 q896 (Cash.Proof.left0 _ _ _ _ _ q897 q898)
     have q900 := @Cash.Proof.cLeaf ℝ q9 q521 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q901 := Cash.Proof.both _ _ _ _ _ _ _ q897 q900 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q902 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q673) rfl
     have q903 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q521) rfl
     let q904 := Cash.Proof.leaf ⟨0, 1, 1⟩ q521
     have q905 := Cash.Proof.mulL _ _ _ _ _ _ q902 q903 (@Cash.Proof.aj ℝ q9 q674 q904)
     have q906 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q905 (Cash.L.negD _ _ 4 q901 (Cash.L.packD _ _ q899))
     have q907 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q674 q904) Cash.Proof.Kind.eq q906
     have q908 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 20000, 0⟩) (⟨0, 20000, 0⟩) (@Cash.Proof.epsR ℝ q9 q673) rfl
     have q909 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 20000, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q521) rfl
     let q910 := Cash.Proof.leaf ⟨0, 20000, 0⟩ q673
     have q911 := @Cash.Proof.aj ℝ q9 q910 (Cash.Proof.leaf ⟨10000, 0, 0⟩ q521)
     have q912 := Cash.Proof.heqMul _ _ _ q907 (Cash.Proof.mulL _ _ _ _ _ _ q908 q909 q911)
     have q913 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q890 q895) q912 (@Cash.Proof.both ℝ _ q893 q894 q910 _ _ _ _ (@Cash.Proof.aj ℝ _ q893 q910) (@Cash.Proof.aj ℝ _ q894 _) (@Cash.Proof.aj ℝ _ _ _))
     let q914 := Cash.Proof.pre (Cash.L.Lg q313) 1 Cash.Proof.eps
     have q915 := @Cash.Proof.aLeaf ℝ q9 q914 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q916 := @Cash.Proof.cLeaf ℝ q9 q914 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q917 := Cash.Proof.pre (Cash.L.Lg q311) 1 Cash.Proof.eps
     let q918 := Cash.Proof.leaf ⟨1, 0, 0⟩ q917
     have q919 := Cash.Proof.left1 _ _ _ _ _ q916 (@Cash.Proof.azr ℝ q9 q918)
     have q920 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q313) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q311) q465 q915 q919
     have q921 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q917) (@Eq.refl Bool true)
     have q922 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q9 q914) (@Eq.refl Bool true)
     let q923 := Cash.Proof.leaf ⟨1280000, 0, 0⟩ q917
     let q924 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q914
     have q925 := Cash.Proof.mulL _ _ _ _ _ _ q921 q922 (@Cash.Proof.aj ℝ q9 q923 q924)
     have q926 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q920)) q925
     have q927 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q913 q926 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q923 q924 _ _ _ (@Cash.Proof.aj ℝ _ _ q923) (@Cash.Proof.aj ℝ _ _ q924)) (@Cash.Proof.aj ℝ _ _ _))
     have q928 := @Cash.Proof.cLeaf ℝ q9 q521 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
     have q929 := @Cash.Proof.right1 ℝ _ q894 (Cash.Proof.leaf ⟨10000, 0, 0⟩ q521) (Cash.Proof.leaf ⟨0, 10000, 0⟩ q521) Cash.Proof.z q894 q928 (@Cash.Proof.azr ℝ q9 q894)
     have q930 := Cash.Proof.right0 _ _ _ _ _ q929 (@Cash.Proof.aj ℝ q9 q894 q923)
     let q931 := Cash.Proof.node q865 q875
     let q932 := Cash.Proof.node q894 q923
     have q933 := Cash.Proof.left1 _ _ _ _ _ q930 (@Cash.Proof.aj ℝ q9 q931 q932)
     let q934 := Cash.Proof.node q931 q932
     have q935 := Cash.Proof.right0 _ _ _ _ _ q933 (@Cash.Proof.aj ℝ q9 q934 q924)
     let q936 := Cash.Proof.node q893 q910
     let q937 := Cash.Proof.node q934 q924
     have q938 := Cash.Proof.right1 _ _ _ _ _ q935 (@Cash.Proof.aj ℝ q9 q936 q937)
     have q939 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q936 q937) q866
     have q940 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q878 q927 (Cash.Proof.left0 _ _ _ _ _ q938 q939)
     have q941 := @Cash.Proof.cLeaf ℝ q9 q740 (⟨0, 1599999968, 0⟩) (⟨1599999968, 0, 0⟩) rfl
     have q942 := @Cash.Proof.right0 ℝ _ q894 q923 q750 Cash.Proof.z q923 q941 (@Cash.Proof.azl ℝ q9 q923)
     let q943 := Cash.Proof.node q931 q923
     have q944 := @Cash.Proof.right1 ℝ _ q931 q932 q750 q923 q943 q942 (@Cash.Proof.aj ℝ q9 q931 q923)
     have q945 := Cash.Proof.left1 _ _ _ _ _ q944 (@Cash.Proof.aj ℝ q9 q849 q943)
     let q946 := Cash.Proof.node q849 q943
     let q947 := Cash.Proof.node q792 q924
     have q948 := Cash.Proof.both _ _ _ _ _ _ _ q945 (@Cash.Proof.aj ℝ q9 q792 q924) (@Cash.Proof.aj ℝ q9 q946 q947)
     let q949 := Cash.Proof.node q936 q834
     let q950 := Cash.Proof.node q946 q947
     have q951 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q834 q936) q948 (@Cash.Proof.aj ℝ q9 q949 q950)
     let q952 := Cash.Proof.node q762 q866
     have q953 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q952
     have q954 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q762 q866) q953
     have q955 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q949 q950) (Cash.Proof.node (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q952)
     have q956 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q857 q940 (Cash.Proof.both _ _ _ _ _ _ _ q951 q954 q955)
     have q957 := @Cash.Proof.aLeaf ℝ q9 q649 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q958 := @Cash.Proof.cLeaf ℝ q9 q649 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q959 := Cash.Proof.pre (Cash.L.Lg q315) 1 Cash.Proof.eps
     let q960 := Cash.Proof.leaf ⟨1, 0, 0⟩ q959
     have q961 := Cash.Proof.left0 _ _ _ _ _ q958 (@Cash.Proof.azl ℝ q9 q960)
     have q962 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q317) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q315) q457 q957 q961
     have q963 := @Cash.Proof.cLeaf ℝ q9 q959 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q964 := Cash.Proof.both _ _ _ _ _ _ _ q958 q963 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q965 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q649) rfl
     have q966 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q959) rfl
     let q967 := Cash.Proof.leaf ⟨0, 1, 1⟩ q959
     have q968 := Cash.Proof.mulL _ _ _ _ _ _ q965 q966 (@Cash.Proof.aj ℝ q9 q650 q967)
     have q969 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q968 (Cash.L.negD _ _ 4 q964 (Cash.L.packD _ _ q962))
     have q970 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q650 q967) Cash.Proof.Kind.eq q969
     have q971 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q9 q649) rfl
     have q972 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q959) rfl
     let q973 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q649
     have q974 := @Cash.Proof.aj ℝ q9 q973 (Cash.Proof.leaf ⟨2560000, 0, 0⟩ q959)
     have q975 := Cash.Proof.heqMul _ _ _ q970 (Cash.Proof.mulL _ _ _ _ _ _ q971 q972 q974)
     let q976 := Cash.Proof.pre (Cash.L.Lg q307) 1 Cash.Proof.eps
     have q977 := @Cash.Proof.aLeaf ℝ q9 q976 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q978 := @Cash.Proof.cLeaf ℝ q9 q976 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q979 := Cash.Proof.pre (Cash.L.Lg q305) 1 Cash.Proof.eps
     let q980 := Cash.Proof.leaf ⟨1, 0, 0⟩ q979
     have q981 := Cash.Proof.left1 _ _ _ _ _ q978 (@Cash.Proof.azr ℝ q9 q980)
     have q982 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q307) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q305) q477 q977 q981
     have q983 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨160000, 0, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q979) (@Eq.refl Bool true)
     have q984 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨160000, 0, 0⟩) (⟨0, 320000, 0⟩) (@Cash.Proof.epsR ℝ q9 q976) (@Eq.refl Bool true)
     let q985 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q979
     let q986 := Cash.Proof.leaf ⟨0, 320000, 0⟩ q976
     have q987 := Cash.Proof.mulL _ _ _ _ _ _ q983 q984 (@Cash.Proof.aj ℝ q9 q985 q986)
     have q988 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q982)) q987
     have q989 := Cash.Proof.hadd _ _ _ _ _ q975 q988 (@Cash.Proof.right0 ℝ _ q985 q986 _ _ _ (@Cash.Proof.left1 ℝ _ q973 _ q985 _ _ (@Cash.Proof.aj ℝ _ _ q985) (@Cash.Proof.aj ℝ _ q973 _)) (@Cash.Proof.aj ℝ _ _ q986))
     have q997 := fun (q995 : Cash.L.D q239 6) => Cash.L.Product.conflict _ _ _ q241 _ _ _ (Cash.L.refute _ _ q574) (Cash.L.refute _ _ q574) q995 rfl
     have q998 := Cash.Proof.preB q194 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps)
     have q999 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q998 rfl
     have q1001 := fun (q994 : Cash.L.D q223 6) => Cash.L.Product.conflict _ _ _ q999 _ _ _ (Cash.L.refute _ _ q997) (Cash.L.refute _ _ q997) q994 (@Eq.refl Bool true)
     have q1003 := fun (q993 : Cash.L.D q195 6) => Cash.L.Product.conflict _ _ _ q225 _ _ _ (Cash.L.refute _ _ q1001) (Cash.L.refute _ _ q1001) q993 rfl
     have q1005 := fun (q992 : Cash.L.D q197 6) => Cash.L.Product.conflict _ _ _ q199 _ _ _ (Cash.L.refute _ _ q1003) (Cash.L.refute _ _ q1003) q992 rfl
     have q1006 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q9 q194)
     have q1007 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1006 q528) q532
     have q1008 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1007 q536) (@Cash.Proof.normAtom ℝ q9 q194) q540
     have q1009 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1008 q544) (@Cash.Proof.normAtom ℝ q9 q194) q548
     have q1010 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1009 q552) (@Cash.Proof.normAtom ℝ q9 q194) q556
     have q1011 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1010 q560) q564
     have q1012 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1011 q568) q210
     have q1013 := Cash.Proof.powSucc _ _ _ _ _ q1012 (@Cash.Proof.normAtom ℝ q9 q194) q262
     have q1014 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1013 q241) q999
     have q1015 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1014 q225) q199
     have q1016 := @Cash.Proof.cLeaf ℝ q9 q196 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1017 := @Cash.Proof.normNeg ℝ _ (q194 ^ 10000) q197 (Cash.Proof.leaf ⟨0, 1, 0⟩ q196) q1015 q1016
     have q1018 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q9 (Nat.cast q46)) q1017 (@Cash.Proof.ajs ℝ _ q57 _)
     have q1019 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1018 (And.left q48)
     have q1020 := @Cash.Proof.cLeaf ℝ q9 q196 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1021 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q196) q57 q197 (Cash.Proof.leaf ⟨0, 1, 0⟩ q49) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1020 q50 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1022 := Cash.Proof.both _ _ _ _ _ _ _ q1016 q55 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1023 := Cash.L.negD _ _ 6 q1022 (Cash.L.negD _ _ 5 q1021 (Cash.L.packD _ _ q1019))
     have q1024 := Cash.Proof.left0 _ _ _ _ _ q1020 (@Cash.Proof.azl ℝ q9 q57)
     have q1025 := @Cash.Proof.cLeaf ℝ q9 q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1026 := Cash.Proof.left0 _ _ _ _ _ q1025 (@Cash.Proof.azl ℝ q9 q64)
     have q1027 := @Cash.Proof.cLeaf ℝ q9 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1028 := Cash.Proof.both _ _ _ _ _ _ _ q1027 q67 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q1029 := Cash.Proof.node q204 q69
     have q1030 := Cash.L.negD _ _ _ q1028 (@Cash.L.topD ℝ q9 q1029)
     have q1032 := fun (q991 : Cash.L.D q57 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q197) q1024 q1026 _ _ 5 7 q991
       (Cash.L.refute _ _ q1005) q1023 q1030 (@Eq.refl Bool true)
     have q1034 := fun (q990 : Cash.L.D q72 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q45) q60 q65 _ _ 6 1 (Cash.L.refute _ _ q1032)
       (@Cash.L.topD ℝ q9 q45) (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q54)) (@Cash.L.negD ℝ _ q72 _ 2 q71 q990) rfl
     have q1035 := @Cash.L.unpackD ℝ q9 q72 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1034)
     have q1036 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q989 q1035 (@Cash.Proof.both ℝ _ _ q986 q68 q69 _ _ _ (@Cash.Proof.left1 ℝ _ q973 _ q68 _ _ (@Cash.Proof.aj ℝ _ _ q68) (@Cash.Proof.aj ℝ _ q973 _)) (@Cash.Proof.ajs ℝ _ q986 q69)
       (@Cash.Proof.aj ℝ _ _ _))
     let q1037 := Cash.Proof.pre (Cash.L.Lg q301) 1 Cash.Proof.eps
     have q1038 := @Cash.Proof.aLeaf ℝ q9 q1037 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1039 := @Cash.Proof.cLeaf ℝ q9 q1037 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1040 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q670)
     have q1041 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q301) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q299) q489 q1038 (Cash.Proof.left1 _ _ _ _ _ q1039 q1040)
     have q1042 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q670) rfl
     have q1043 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@Cash.Proof.epsR ℝ q9 q1037) (@Eq.refl Bool true)
     let q1044 := Cash.Proof.leaf ⟨40000, 0, 0⟩ q670
     let q1045 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q1037
     have q1046 := Cash.Proof.mulL _ _ _ _ _ _ q1042 q1043 (@Cash.Proof.aj ℝ q9 q1044 q1045)
     have q1047 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1041)) q1046
     have q1048 := @Cash.Proof.aLeaf ℝ q9 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1049 := @Cash.Proof.cLeaf ℝ q9 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1050 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q782)
     have q1051 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q325) q437 q1048 (Cash.Proof.left0 _ _ _ _ _ q1049 q1050)
     have q1052 := @Cash.Proof.cLeaf ℝ q9 q782 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1053 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q13) (Cash.Proof.leaf ⟨1, 0, 0⟩ q782) (Cash.Proof.leaf ⟨2, 0, 0⟩ q13) (Cash.Proof.leaf ⟨0, 1, 0⟩ q782) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1049 q1052
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1054 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
     have q1055 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q782) rfl
     let q1056 := Cash.Proof.leaf ⟨0, 1, 1⟩ q782
     have q1057 := Cash.Proof.mulL _ _ _ _ _ _ q1054 q1055 (@Cash.Proof.aj ℝ q9 q14 q1056)
     have q1058 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1057 (Cash.L.negD _ _ 4 q1053 (Cash.L.packD _ _ q1051))
     have q1059 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q14 q1056) Cash.Proof.Kind.eq q1058
     have q1060 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q9 q13) rfl
     have q1061 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960000, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q782) rfl
     let q1062 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q13
     let q1063 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ q782
     have q1064 := Cash.Proof.mulL _ _ _ _ _ _ q1060 q1061 (@Cash.Proof.aj ℝ q9 q1062 q1063)
     let q1065 := Cash.Proof.pre (Cash.L.Lg q321) 1 Cash.Proof.eps
     have q1066 := @Cash.Proof.aLeaf ℝ q9 q1065 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1067 := @Cash.Proof.cLeaf ℝ q9 q1065 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1068 := @Cash.Proof.left1 ℝ _ q653 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1065) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1065) Cash.Proof.z q653 q1067 (@Cash.Proof.azr ℝ q9 q653)
     have q1069 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q321) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q319) q449 q1066 q1068
     have q1070 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨5120000, 0, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q651) rfl
     have q1071 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨5120000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q9 q1065) (@Eq.refl Bool true)
     let q1072 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q651
     let q1073 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q1065
     have q1074 := Cash.Proof.mulL _ _ _ _ _ _ q1070 q1071 (@Cash.Proof.aj ℝ q9 q1072 q1073)
     have q1075 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1069)) q1074
     have q1076 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1059 q1064) q1075 (@Cash.Proof.right0 ℝ _ q1072 q1073 _ _ _ (@Cash.Proof.left1 ℝ _ q1062 q1063 q1072 _ _ (@Cash.Proof.aj ℝ _ q1063 q1072) (@Cash.Proof.aj ℝ _ q1062 _))
       (@Cash.Proof.aj ℝ _ _ q1073))
     have q1077 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1047 q1076 (@Cash.Proof.both ℝ _ q1044 q1045 _ q1073 _ _ _ (@Cash.Proof.right1 ℝ _ q1062 _ q1044 _ _ (@Cash.Proof.aj ℝ _ q1044 _) (@Cash.Proof.aj ℝ _ q1062 _))
       (@Cash.Proof.ajs ℝ _ q1045 q1073) (@Cash.Proof.aj ℝ _ _ _))
     let q1079 := Cash.Proof.node q429 (Cash.Proof.node q960 (Cash.Proof.leaf ⟨0, 1, 0⟩ q914))
     have q1080 := @Cash.Proof.cLeaf ℝ q9 q959 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1081 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q914)
     have q1082 := Cash.Proof.both _ _ _ _ _ _ _ q423 (Cash.Proof.left0 _ _ _ _ _ q1080 q1081) q1081
     have q1083 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q315) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q313) q461
       (@Cash.Proof.ajs ℝ q9 q960 q429) q1082
     have q1084 := @Cash.L.weaken ℝ _ q313 1 3 rfl (Cash.L.refute _ _ q463)
     have q1085 := @Cash.Proof.cLeaf ℝ q9 q914 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1086 := @Cash.Proof.both ℝ _ q960 (Cash.Proof.leaf ⟨0, 1, 0⟩ q914) (Cash.Proof.leaf ⟨0, 1, 0⟩ q959) (Cash.Proof.leaf ⟨1, 0, 0⟩ q914) Cash.Proof.z Cash.Proof.z Cash.Proof.z q963 q1085 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1087 := Cash.Proof.both _ _ _ _ _ _ _ q427 q1086 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1089 := fun (q1078 : Cash.L.D q1079 3) => Cash.L.orClash _ _ _ _ q1083 q1084 (Cash.L.negD _ _ _ q1087 q1078)
     have q1090 := @Cash.L.unpackD ℝ q9 q1079 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1089)
     have q1091 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q1092 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q9 q959) rfl
     have q1093 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q914) rfl
     let q1094 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q959
     let q1095 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ q914
     have q1096 := Cash.Proof.mulL _ _ _ _ _ _ q1092 q1093 (@Cash.Proof.aj ℝ q9 q1094 q1095)
     let q1097 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q422
     have q1098 := @Cash.Proof.aj ℝ q9 q1097 (Cash.Proof.node q1094 q1095)
     have q1099 := Cash.Proof.heqMul _ _ _ q1090 (Cash.Proof.mulL _ _ _ _ _ _ q1091 q1096 q1098)
     let q1100 := Cash.Proof.node q1044 (Cash.Proof.node q1063 q1072)
     let q1101 := Cash.Proof.node q1100 q1095
     have q1102 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1100 q1095) (@Cash.Proof.aj ℝ q9 q1094 q1101)
     let q1103 := Cash.Proof.node q1094 q1101
     have q1104 := Cash.Proof.left1 _ _ _ _ _ q1102 (@Cash.Proof.aj ℝ q9 q1062 q1103)
     let q1105 := Cash.Proof.node q1062 q1103
     have q1106 := Cash.Proof.right1 _ _ _ _ _ q1104 (@Cash.Proof.aj ℝ q9 q1097 q1105)
     have q1107 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1097 q1105) (Cash.Proof.node q1073 q1045)
     have q1108 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1077 q1099 (Cash.Proof.left0 _ _ _ _ _ q1106 q1107)
     have q1109 := @Cash.Proof.cLeaf ℝ q9 q959 (⟨2560000, 0, 0⟩) (⟨0, 2560000, 0⟩) rfl
     have q1110 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨2560000, 0, 0⟩ q959) q985 q1094 Cash.Proof.z q985 q1109 (@Cash.Proof.azl ℝ q9 q985)
     have q1111 := Cash.Proof.left0 _ _ _ _ _ q1110 (@Cash.Proof.aj ℝ q9 q985 q68)
     let q1112 := Cash.Proof.node q985 q68
     have q1113 := Cash.Proof.right0 _ _ _ _ _ q1111 (@Cash.Proof.aj ℝ q9 q1112 q1101)
     let q1114 := Cash.Proof.node q1112 q1101
     have q1115 := Cash.Proof.right1 _ _ _ _ _ q1113 (@Cash.Proof.aj ℝ q9 q1062 q1114)
     let q1116 := Cash.Proof.node q973 q1097
     let q1117 := Cash.Proof.node q1062 q1114
     have q1118 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q973 q1097) q1115 (@Cash.Proof.aj ℝ q9 q1116 q1117)
     let q1119 := Cash.Proof.node q986 q1045
     have q1120 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q986 q1045) (@Cash.Proof.aj ℝ q9 q1073 q1119)
     let q1121 := Cash.Proof.node q1073 q1119
     have q1122 := Cash.Proof.left1 _ _ _ _ _ q1120 (@Cash.Proof.aj ℝ q9 q69 q1121)
     have q1123 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1116 q1117) (Cash.Proof.node q69 q1121)
     have q1124 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1036 q1108 (Cash.Proof.both _ _ _ _ _ _ _ q1118 q1122 q1123)
     have q1125 := @Cash.Proof.aLeaf ℝ q9 q13 (⟨40959999, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 1, 0⟩) rfl
     let q1126 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
     have q1127 := Cash.Proof.left0 _ _ _ _ _ q1125 (@Cash.Proof.aj ℝ q9 q1126 q826)
     let q1128 := Cash.Proof.node q1126 q826
     have q1129 := Cash.Proof.left1 _ _ _ _ _ q1127 (@Cash.Proof.aj ℝ q9 q791 q1128)
     let q1130 := Cash.Proof.node q791 q1128
     have q1131 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨3199999936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1130
     let q1132 := Cash.Proof.node (Cash.Proof.leaf ⟨3199999936, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1130
     have q1133 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1129 q1131) (@Cash.Proof.aj ℝ q9 q749 q1132)
     let q1134 := Cash.Proof.node q749 q1132
     have q1135 := Cash.Proof.left0 _ _ _ _ _ q1133 (@Cash.Proof.aj ℝ q9 q1134 q943)
     have q1136 := @Cash.Proof.cLeaf ℝ q9 q914 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
     have q1137 := @Cash.Proof.cLeaf ℝ q9 q782 (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
     have q1138 := @Cash.Proof.right0 ℝ _ q1063 q1072 q792 Cash.Proof.z q1072 q1137 (@Cash.Proof.azl ℝ q9 q1072)
     let q1139 := Cash.Proof.node q1044 q1072
     have q1140 := @Cash.Proof.right1 ℝ _ q1044 (Cash.Proof.node q1063 q1072) q792 q1072 q1139 q1138 (@Cash.Proof.aj ℝ q9 q1044 q1072)
     have q1141 := Cash.Proof.both _ _ _ _ _ _ _ q1140 q1136 (@Cash.Proof.azr ℝ q9 q1139)
     have q1142 := @Cash.Proof.right1 ℝ _ q1112 q1101 q947 q1139 (Cash.Proof.node q1112 q1139) q1141 (@Cash.Proof.aj ℝ q9 q1112 q1139)
     have q1143 := Cash.Proof.both _ _ _ _ _ _ _ q1135 q1142 (@Cash.Proof.aj ℝ _ _ _)
     have q1144 := @Cash.Proof.aLeaf ℝ q9 q422 (⟨0, 81919998, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 84479998, 0⟩) rfl
     let q1145 := Cash.Proof.node q973 q910
     have q1146 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q910 q973) (@Cash.Proof.aj ℝ q9 q893 q1145)
     let q1147 := Cash.Proof.node q893 q1145
     let q1148 := Cash.Proof.leaf ⟨0, 84479998, 0⟩ q422
     have q1149 := Cash.Proof.both _ _ _ _ _ _ _ q1146 q1144 (@Cash.Proof.aj ℝ q9 q1147 q1148)
     have q1150 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1147 q1148) (Cash.Proof.node (Cash.Proof.node q1134 q943) (Cash.Proof.node q1112 q1139))
     have q1151 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q69
     let q1152 := Cash.Proof.node q866 q986
     have q1153 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q866 q986) (@Cash.Proof.aj ℝ q9 q1152 q1045)
     let q1154 := Cash.Proof.node q1073 q762
     let q1155 := Cash.Proof.node q1152 q1045
     have q1156 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q762 q1073) q1153 (@Cash.Proof.aj ℝ q9 q1154 q1155)
     have q1157 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 113726169154048, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q69) (Cash.Proof.node q1154 q1155)
     have q1158 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1149 q1143 q1150) (Cash.Proof.both _ _ _ _ _ _ _ q1151 q1156 q1157) (@Cash.Proof.aj ℝ _ _ _)
     have q1159 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q956 q1124 q1158
     have q1160 := @Cash.Proof.cLeaf ℝ q9 q383 (⟨3199999936, 0, 0⟩) (⟨0, 3199999936, 0⟩) rfl
     have q1161 := @Cash.Proof.cLeaf ℝ q9 q649 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
     have q1162 := @Cash.Proof.cLeaf ℝ q9 q673 (⟨20000, 0, 0⟩) (⟨0, 20000, 0⟩) rfl
     have q1163 := @Cash.Proof.both ℝ _ q664 q679 q973 q910 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1161 q1162 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1164 := @Cash.Proof.both ℝ _ q643 q684 q893 q1145 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1160 q1163 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1165 := @Cash.Proof.left1 ℝ _ q631 q685 q1147 Cash.Proof.z q631 q1164 (@Cash.Proof.azr ℝ q9 q631)
     have q1166 := @Cash.Proof.aLeaf ℝ q9 q422 (⟨94879998, 0, 0⟩) (⟨0, 84479998, 0⟩) (⟨10400000, 0, 0⟩) rfl
     have q1167 := Cash.Proof.both _ _ _ _ _ _ _ q1165 q1166 (@Cash.Proof.aj ℝ _ q631 _)
     have q1168 := @Cash.Proof.aj ℝ q9 q725 (Cash.Proof.node q631 (Cash.Proof.leaf ⟨10400000, 0, 0⟩ q422))
     have q1169 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 3199999936, 0⟩) (⟨3199999936, 0, 0⟩) rfl
     have q1170 := Cash.Proof.right0 _ _ _ _ _ q1169 (@Cash.Proof.azl ℝ q9 q1130)
     have q1171 := Cash.Proof.right1 _ _ _ _ _ q1170 (@Cash.Proof.aj ℝ q9 q749 q1130)
     have q1172 := @Cash.Proof.cLeaf ℝ q9 q424 (⟨0, 99999998, 0⟩) (⟨99999998, 0, 0⟩) rfl
     have q1173 := @Cash.Proof.aLeaf ℝ q9 q258 (⟨0, 16, 0⟩) (⟨10000, 0, 0⟩) (⟨9984, 0, 0⟩) rfl
     let q1174 := Cash.Proof.leaf ⟨9984, 0, 0⟩ q258
     have q1175 := Cash.Proof.both _ _ _ _ _ _ _ q1172 q1173 (@Cash.Proof.azl ℝ q9 q1174)
     have q1176 := Cash.Proof.right0 _ _ _ _ _ q1175 (@Cash.Proof.aj ℝ q9 q1174 q923)
     let q1177 := Cash.Proof.node q749 q1130
     let q1178 := Cash.Proof.node q1174 q923
     have q1179 := Cash.Proof.both _ _ _ _ _ _ _ q1171 q1176 (@Cash.Proof.aj ℝ q9 q1177 q1178)
     have q1180 := @Cash.Proof.cLeaf ℝ q9 q670 (⟨0, 40000, 0⟩) (⟨40000, 0, 0⟩) rfl
     have q1181 := @Cash.Proof.cLeaf ℝ q9 q651 (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) rfl
     have q1182 := @Cash.Proof.both ℝ _ q680 q667 q1044 q1072 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1180 q1181 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q1183 := Cash.Proof.node q985 q617
     have q1184 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q617 q985) (@Cash.Proof.aj ℝ q9 q1183 q68)
     let q1185 := Cash.Proof.node q1183 q68
     have q1186 := Cash.Proof.both _ _ _ _ _ _ _ q1184 q1182 (@Cash.Proof.azr ℝ q9 q1185)
     have q1187 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1177 q1178) q1185
     have q1188 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1167 q1168) (Cash.Proof.both _ _ _ _ _ _ _ q1179 q1186 q1187) (@Cash.Proof.aj ℝ _ _ _)
     have q1189 := @Cash.Proof.aLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 11277876760901524133399, 2550⟩) (⟨0, 113726169154048, 2550⟩) (⟨0, 11277876874627693287447, 2550⟩) rfl
     have q1190 := Cash.Proof.right0 _ _ _ _ _ q1189 (@Cash.Proof.aj ℝ _ _ q69)
     let q1191 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 11277876874627693287447, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q69
     have q1192 := Cash.Proof.left1 _ _ _ _ _ q1190 (@Cash.Proof.aj ℝ q9 q234 q1191)
     let q1193 := Cash.Proof.node q220 q1154
     have q1194 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q220 q1154) (@Cash.Proof.aj ℝ q9 q1193 q1155)
     have q1195 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q234 q1191) (Cash.Proof.node q1193 q1155)
     have q1196 := Cash.Proof.both _ _ _ _ _ _ _ q1188 (Cash.Proof.both _ _ _ _ _ _ _ q1192 q1194 q1195) (@Cash.Proof.aj ℝ _ _ _)
     have q1197 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q739 q1159 q1196
     have q1198 := @Cash.Proof.aLeaf ℝ q9 q245 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1199 := @Cash.Proof.cLeaf ℝ q9 q245 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1200 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q226)
     have q1201 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q239) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q223) q999 q1198 (Cash.Proof.left0 _ _ _ _ _ q1199 q1200)
     have q1202 := @Cash.Proof.cLeaf ℝ q9 q226 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1203 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q245) (Cash.Proof.leaf ⟨1, 0, 0⟩ q226) (Cash.Proof.leaf ⟨2, 0, 0⟩ q245) (Cash.Proof.leaf ⟨0, 1, 0⟩ q226) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1199 q1202
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1204 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     have q1205 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q226) rfl
     let q1206 := Cash.Proof.leaf ⟨0, 1, 1⟩ q226
     have q1207 := Cash.Proof.mulL _ _ _ _ _ _ q1204 q1205 (@Cash.Proof.aj ℝ q9 q246 q1206)
     have q1208 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1207 (Cash.L.negD _ _ 4 q1203 (Cash.L.packD _ _ q1201))
     have q1209 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q246 q1206) Cash.Proof.Kind.eq q1208
     have q1210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q9 q245) rfl
     have q1211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q226) rfl
     let q1212 := Cash.Proof.leaf ⟨0, 8, 0⟩ q245
     let q1213 := Cash.Proof.leaf ⟨4, 0, 0⟩ q226
     have q1214 := Cash.Proof.mulL _ _ _ _ _ _ q1210 q1211 (@Cash.Proof.aj ℝ q9 q1212 q1213)
     have q1215 := @Cash.Proof.hpos ℝ q9 (⟨50000000, 0, 34657358⟩) rfl
     have q1216 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
     have q1217 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
     have q1218 := Cash.L.log2Lower _ _ q180 (Cash.Proof.left0 _ _ _ _ _ q1216 q1217)
     have q1219 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1220 := Cash.Proof.both _ _ _ _ _ _ _ q1216 q1219 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1221 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q1222 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q185 rfl
     have q1223 := Cash.Proof.mulL _ _ _ _ _ _ q1221 q1222 (@Cash.Proof.aj ℝ _ _ _)
     have q1224 := Cash.L.posScaleD _ _ _ 2 q1215 q1223 (Cash.L.negD _ _ 1 q1220 (Cash.L.packD _ _ q1218))
     have q1225 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
     have q1226 := Cash.Proof.both _ _ _ _ _ _ _ q373 q1225 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1227 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
       ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q1226 q1224)
     have q1228 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨390861427601769957604940872473, 0, 127549999999⟩) (⟨0, 390861427601769957604940872473, 127549999999⟩) (@Cash.Proof.epsL ℝ q9 Cash.Proof.eps) rfl
     have q1229 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨390861427601769957604940872473, 0, 127549999999⟩) (⟨11277876874627693287447, 0, 2550⟩) q185 rfl
     have q1230 := Cash.Proof.mulL _ _ _ _ _ _ q1228 q1229 (@Cash.Proof.aj ℝ _ _ _)
     let q1231 := Cash.Proof.pre (Cash.L.Lg q291) 1 Cash.Proof.eps
     have q1232 := @Cash.Proof.aLeaf ℝ q9 q1231 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1233 := @Cash.Proof.cLeaf ℝ q9 q1231 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1234 := Cash.Proof.pre (Cash.L.Lg q289) 1 Cash.Proof.eps
     let q1235 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1234
     have q1236 := Cash.Proof.left1 _ _ _ _ _ q1233 (@Cash.Proof.azr ℝ q9 q1235)
     have q1237 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q291) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q289) q532 q1232 q1236
     have q1238 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1234) (@Eq.refl Bool true)
     have q1239 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q9 q1231) (@Eq.refl Bool true)
     let q1240 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q1234
     let q1241 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q1231
     have q1242 := Cash.Proof.mulL _ _ _ _ _ _ q1238 q1239 (@Cash.Proof.aj ℝ q9 q1240 q1241)
     have q1243 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1237)) q1242
     let q1245 := Cash.Proof.leaf ⟨1, 0, 0⟩ q17
     let q1246 := Cash.Proof.pre (Cash.L.Lg q123) 1 Cash.Proof.eps
     let q1247 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1246
     let q1248 := Cash.Proof.node q1245 (Cash.Proof.node q1247 q155)
     have q1249 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1250 := @Cash.Proof.cLeaf ℝ q9 q1246 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1251 := Cash.Proof.left0 _ _ _ _ _ q1250 (@Cash.Proof.azl ℝ q9 q148)
     have q1252 := Cash.Proof.both _ _ _ _ _ _ _ q1249 q1251 (@Cash.Proof.azl ℝ q9 q148)
     have q1253 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q123) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q16) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q124) q122
       (@Cash.Proof.ajs ℝ q9 q1247 q1245) q1252
     have q1256 := @Cash.Proof.cLeaf ℝ q9 q17 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1257 := @Cash.Proof.cLeaf ℝ q9 q1246 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1258 := Cash.Proof.both _ _ _ _ _ _ _ q1257 q152 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1259 := Cash.Proof.both _ _ _ _ _ _ _ q1256 q1258 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1267 := fun (q1265 : Cash.L.D q1029 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q197) q1024 q1026 _ _ 5 2 (@Cash.L.topD ℝ q9 q57)
       (Cash.L.refute _ _ q1005) q1023 (@Cash.L.negD ℝ _ q1029 _ 1 q1028 q1265) rfl
     have q1268 := Cash.L.negD _ _ _ q1028 (Cash.L.refute _ _ q1267)
     let q1269 := Cash.Proof.leaf ⟨0, 1, 0⟩ q203
     have q1270 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1269 q64) Cash.Proof.Kind.ge q1268
     let q1272 := Cash.Proof.pre (Cash.L.Lg q42) 1 Cash.Proof.eps
     let q1273 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1272
     let q1274 := Cash.Proof.pre (Real.log q2) 1 Cash.Proof.eps
     let q1275 := Cash.Proof.node q1273 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1274)
     let q1276 := Cash.Proof.node q154 q1275
     have q1277 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q9 q2) (@Cash.Proof.normAtom ℝ q9 (Real.log q2))
     let q1278 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1274
     let q1279 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1272
     have q1280 := @Cash.Proof.cLeaf ℝ q9 q1272 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1281 := @Cash.Proof.cLeaf ℝ q9 q1274 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1282 := @Cash.Proof.both ℝ _ q1273 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1274) q1279 q1278 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1280 q1281 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1283 := Cash.Proof.left1 _ _ _ _ _ q1282 (@Cash.Proof.azr ℝ q9 q154)
     have q1284 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1277 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q42) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q37) q39 (@Cash.Proof.ajs ℝ q9 q1278 q1279) q1283
     have q1292 := fun (q1290 : Cash.L.D q45 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q57) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q45) q60 q65 _ _ 6 7 (Cash.L.refute _ _ q1032) q1290
       (Cash.L.negD _ _ 5 q58 (Cash.L.packD _ _ q54)) (Cash.L.negD _ _ _ q71 (@Cash.L.topD ℝ q9 q72)) rfl
     have q1294 := fun (q1289 : Cash.L.D q42 6) => Cash.L.Product.conflict _ _ _ q128 _ _ _ (Cash.L.refute _ _ q1292) (Cash.L.refute _ _ q108) q1289 rfl
     let q1301 := Cash.Proof.pre (Cash.L.Lg q303) 1 Cash.Proof.eps
     let q1302 := Cash.Proof.node (Cash.Proof.node q429 q980) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1301)
     have q1303 := @Cash.Proof.cLeaf ℝ q9 q979 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1304 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q422) (Cash.Proof.leaf ⟨0, 1, 0⟩ q979) q429 q980 Cash.Proof.z Cash.Proof.z Cash.Proof.z q423 q1303 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q1305 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1301
     have q1306 := Cash.Proof.left0 _ _ _ _ _ q1304 (@Cash.Proof.azl ℝ q9 q1305)
     have q1307 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q305) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q303) q481
       (@Cash.Proof.ajs ℝ q9 q980 q429) q1306
     have q1308 := @Cash.L.weaken ℝ _ q303 1 3 rfl (Cash.L.refute _ _ q483)
     have q1309 := @Cash.Proof.cLeaf ℝ q9 q1301 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1310 := @Cash.Proof.cLeaf ℝ q9 q979 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1311 := @Cash.Proof.both ℝ _ q429 q980 (Cash.Proof.leaf ⟨0, 1, 0⟩ q422) (Cash.Proof.leaf ⟨0, 1, 0⟩ q979) Cash.Proof.z Cash.Proof.z Cash.Proof.z q427 q1310 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1312 := Cash.Proof.both _ _ _ _ _ _ _ q1311 q1309 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1314 := fun (q1300 : Cash.L.D q1302 3) => Cash.L.orClash _ _ _ _ q1307 q1308 (Cash.L.negD _ _ _ q1312 q1300)
     have q1315 := @Cash.L.unpackD ℝ q9 q1302 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1314)
     have q1316 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1301) rfl
     have q1317 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q1318 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q9 q979) rfl
     let q1319 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q422
     let q1320 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q979
     have q1321 := Cash.Proof.mulL _ _ _ _ _ _ q1317 q1318 (@Cash.Proof.aj ℝ q9 q1319 q1320)
     let q1322 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q1301
     have q1323 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1319 q1320) q1322
     have q1324 := Cash.Proof.heqMul _ _ _ q1315 (Cash.Proof.mulL _ _ _ _ _ _ q1321 q1316 q1323)
     let q1327 := Cash.Proof.node (Cash.Proof.leaf ⟨11277876874627693287447, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.node q1240 q1245)
     let q1328 := Cash.Proof.node q64 (Cash.Proof.node q154 q1322)
     let q1329 := Cash.Proof.node q1247 q1275
     have q1330 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1247 q1275) (@Cash.Proof.aj ℝ q9 q1329 q1241)
     let q1331 := Cash.Proof.node q1329 q1241
     have q1332 := Cash.Proof.left0 _ _ _ _ _ q1330 (@Cash.Proof.aj ℝ q9 q1331 q155)
     let q1333 := Cash.Proof.node q1327 q1328
     let q1334 := Cash.Proof.node q1331 q155
     have q1335 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1327 q1328) q1332 (@Cash.Proof.aj ℝ q9 q1333 q1334)
     have q1336 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 390861427601769957604940872473, 127549999999⟩ Cash.Proof.eps) q1269
     let q1337 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 390861427601769957604940872473, 127549999999⟩ Cash.Proof.eps) q1269
     have q1338 := Cash.Proof.right0 _ _ _ _ _ q1336 (@Cash.Proof.aj ℝ q9 q1337 q1319)
     let q1339 := Cash.Proof.node q1337 q1319
     have q1340 := Cash.Proof.right0 _ _ _ _ _ q1338 (@Cash.Proof.aj ℝ q9 q1339 q1320)
     have q1341 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1339 q1320) (Cash.Proof.node q1333 q1334)
     let q1343 := Cash.Proof.node q1269 q1212
     have q1344 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 390861427601769957604940872473, 127549999999⟩ Cash.Proof.eps) q1343
     have q1345 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q1212 q1269) q1344
     let q1346 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 390861427601769957604940872473, 127549999999⟩ Cash.Proof.eps) q1343
     have q1347 := Cash.Proof.right0 _ _ _ _ _ q1345 (@Cash.Proof.aj ℝ q9 q1346 q1319)
     let q1348 := Cash.Proof.node q1346 q1319
     have q1349 := Cash.Proof.right0 _ _ _ _ _ q1347 (@Cash.Proof.aj ℝ q9 q1348 q1320)
     let q1350 := Cash.Proof.node q1213 q1333
     have q1351 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1213 q1333) (@Cash.Proof.aj ℝ q9 q1350 q1334)
     have q1352 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1348 q1320) (Cash.Proof.node q1350 q1334)
     let q1355 := Cash.Proof.node (Cash.Proof.node q617 q68) q1273
     have q1356 := @Cash.L.weaken ℝ _ q42 1 3 rfl (Cash.L.refute _ _ q1294)
     have q1357 := @Cash.Proof.cLeaf ℝ q9 q614 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1358 := Cash.Proof.both _ _ _ _ _ _ _ q1357 q66 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q1359 := Cash.Proof.node q615 q70
     have q1360 := @Cash.Proof.both ℝ _ (Cash.Proof.node q617 q68) q1273 q1359 q1279 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1358 q1280 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1362 := fun (q1354 : Cash.L.D q1355 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q45 q76 q42 q68 q617 q1279 _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q76)
       (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q42) q128 (@Cash.Proof.ajs ℝ _ q68 q617) (@Cash.Proof.left0 ℝ _ _ q1279 _ _ q1279 (@Cash.Proof.both ℝ _ q615 q70 q617 q68 _ _ _ q619 q62 (@Cash.Proof.azl ℝ q9 Cash.Proof.z))
       (@Cash.Proof.azl ℝ _ q1279))) q1356 (Cash.L.negD _ _ _ q1360 q1354)
     have q1363 := @Cash.L.unpackD ℝ q9 q1355 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1362)
     have q1364 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q614) rfl
     have q1365 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (@Cash.Proof.epsR ℝ q9 q61) (@Eq.refl Bool true)
     have q1366 := @Cash.Proof.mulL ℝ _ q617 q68 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q615 q70 q1359 q1364 q1365 (@Cash.Proof.aj ℝ q9 q615 q70)
     have q1367 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1272) (@Eq.refl Bool true)
     have q1368 := @Cash.Proof.mulL ℝ _ (Cash.Proof.node q617 q68) q1273 (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) q1359 q1279 (Cash.Proof.node q1359 q1279) q1366 q1367 (@Cash.Proof.aj ℝ q9 q1359 q1279)
     let q1370 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1246
     let q1371 := Cash.Proof.node q613 (Cash.Proof.node q1370 q1278)
     have q1372 := @Cash.Proof.cLeaf ℝ q9 q612 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1373 := @Cash.Proof.left1 ℝ _ q1247 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1274) q1278 Cash.Proof.z q1247 q1281 (@Cash.Proof.azr ℝ q9 q1247)
     have q1374 := Cash.Proof.both _ _ _ _ _ _ _ q1372 q1373 (@Cash.Proof.azl ℝ q9 q1247)
     have q1375 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1277 (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q611) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q123) q120 (@Cash.Proof.ajs ℝ q9 q1278 q613) q1374
     have q1376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q28) rfl
     have q1378 := @Cash.Proof.cLeaf ℝ q9 q612 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1379 := @Cash.Proof.cLeaf ℝ q9 q1274 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1380 := Cash.Proof.both _ _ _ _ _ _ _ q1250 q1379 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1381 := Cash.Proof.both _ _ _ _ _ _ _ q1378 q1380 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     let q1387 := Cash.Proof.pre (Cash.L.Lg q281) 1 Cash.Proof.eps
     let q1388 := Cash.Proof.pre (Cash.L.Lg q283) 1 Cash.Proof.eps
     let q1389 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1388
     let q1390 := Cash.Proof.node q259 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1387) q1389)
     have q1391 := @Cash.Proof.cLeaf ℝ q9 q1388 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1392 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1387
     have q1393 := Cash.Proof.left1 _ _ _ _ _ q1391 (@Cash.Proof.azr ℝ q9 q1392)
     have q1394 := Cash.Proof.both _ _ _ _ _ _ _ q263 q1393 (@Cash.Proof.azl ℝ q9 q1392)
     have q1395 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q283) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q281) q548
       (@Cash.Proof.ajs ℝ q9 q1389 q259) q1394
     have q1396 := @Cash.L.weaken ℝ _ q281 1 3 rfl (Cash.L.refute _ _ q550)
     have q1397 := @Cash.Proof.cLeaf ℝ q9 q1387 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1398 := @Cash.Proof.cLeaf ℝ q9 q1388 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1399 := Cash.Proof.both _ _ _ _ _ _ _ q1397 q1398 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1400 := Cash.Proof.both _ _ _ _ _ _ _ q576 q1399 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1402 := fun (q1386 : Cash.L.D q1390 3) => Cash.L.orClash _ _ _ _ q1395 q1396 (Cash.L.negD _ _ _ q1400 q1386)
     have q1403 := @Cash.L.unpackD ℝ q9 q1390 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1402)
     have q1404 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q1405 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1387) rfl
     have q1406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q9 q1388) rfl
     have q1407 := Cash.Proof.mulL _ _ _ _ _ _ q1405 q1406 (@Cash.Proof.aj ℝ _ _ _)
     let q1408 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1387
     let q1409 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1388
     have q1410 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 512, 0⟩ q258) (Cash.Proof.node q1408 q1409)
     have q1411 := Cash.Proof.heqMul _ _ _ q1403 (Cash.Proof.mulL _ _ _ _ _ _ q1404 q1407 q1410)
     let q1413 := Cash.Proof.pre (Cash.L.Lg q285) 1 Cash.Proof.eps
     let q1414 := Cash.Proof.pre (Cash.L.Lg q287) 1 Cash.Proof.eps
     let q1415 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1414
     let q1416 := Cash.Proof.node q259 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1413) q1415)
     have q1417 := @Cash.Proof.cLeaf ℝ q9 q1414 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     let q1418 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1413
     have q1419 := Cash.Proof.left1 _ _ _ _ _ q1417 (@Cash.Proof.azr ℝ q9 q1418)
     have q1420 := Cash.Proof.both _ _ _ _ _ _ _ q263 q1419 (@Cash.Proof.azl ℝ q9 q1418)
     have q1421 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q287) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q285) q540
       (@Cash.Proof.ajs ℝ q9 q1415 q259) q1420
     have q1422 := @Cash.L.weaken ℝ _ q285 1 3 rfl (Cash.L.refute _ _ q542)
     have q1423 := @Cash.Proof.cLeaf ℝ q9 q1413 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1424 := @Cash.Proof.cLeaf ℝ q9 q1414 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1425 := Cash.Proof.both _ _ _ _ _ _ _ q1423 q1424 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1426 := Cash.Proof.both _ _ _ _ _ _ _ q576 q1425 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1428 := fun (q1412 : Cash.L.D q1416 3) => Cash.L.orClash _ _ _ _ q1421 q1422 (Cash.L.negD _ _ _ q1426 q1412)
     have q1429 := @Cash.L.unpackD ℝ q9 q1416 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1428)
     have q1430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q1431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1413) rfl
     have q1432 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q9 q1414) rfl
     have q1433 := Cash.Proof.mulL _ _ _ _ _ _ q1431 q1432 (@Cash.Proof.aj ℝ _ _ _)
     let q1434 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1413
     let q1435 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1414
     have q1436 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 1024, 0⟩ q258) (Cash.Proof.node q1434 q1435)
     have q1437 := Cash.Proof.heqMul _ _ _ q1429 (Cash.Proof.mulL _ _ _ _ _ _ q1430 q1433 q1436)
     have q1438 := @Cash.Proof.aLeaf ℝ q9 q258 (⟨0, 512, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1536, 0⟩) rfl
     let q1439 := Cash.Proof.node q1408 q1434
     have q1440 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1408 q1434) (@Cash.Proof.aj ℝ q9 q1439 q1409)
     let q1441 := Cash.Proof.node q1439 q1409
     have q1442 := Cash.Proof.right0 _ _ _ _ _ q1440 (@Cash.Proof.aj ℝ q9 q1441 q1435)
     let q1443 := Cash.Proof.leaf ⟨0, 1536, 0⟩ q258
     have q1444 := @Cash.Proof.aj ℝ q9 q1443 (Cash.Proof.node q1441 q1435)
     have q1445 := Cash.Proof.hadd _ _ _ _ _ q1411 q1437 (Cash.Proof.both _ _ _ _ _ _ _ q1438 q1442 q1444)
     have q1446 := @Cash.Proof.aLeaf ℝ q9 q811 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1447 := @Cash.Proof.cLeaf ℝ q9 q811 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1448 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q211)
     have q1449 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q273) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q207) q568 q1446 (Cash.Proof.left0 _ _ _ _ _ q1447 q1448)
     have q1450 := @Cash.Proof.cLeaf ℝ q9 q211 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1451 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q811) (Cash.Proof.leaf ⟨1, 0, 0⟩ q211) (Cash.Proof.leaf ⟨2, 0, 0⟩ q811) (Cash.Proof.leaf ⟨0, 1, 0⟩ q211) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1447 q1450
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1452 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q811) rfl
     have q1453 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q211) rfl
     let q1454 := Cash.Proof.leaf ⟨0, 1, 1⟩ q211
     have q1455 := Cash.Proof.mulL _ _ _ _ _ _ q1452 q1453 (@Cash.Proof.aj ℝ q9 q812 q1454)
     have q1456 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1455 (Cash.L.negD _ _ 4 q1451 (Cash.L.packD _ _ q1449))
     have q1457 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q812 q1454) Cash.Proof.Kind.eq q1456
     have q1458 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q9 q811) rfl
     have q1459 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q211) rfl
     let q1460 := Cash.Proof.leaf ⟨0, 64, 0⟩ q811
     let q1461 := Cash.Proof.leaf ⟨32, 0, 0⟩ q211
     have q1462 := Cash.Proof.mulL _ _ _ _ _ _ q1458 q1459 (@Cash.Proof.aj ℝ q9 q1460 q1461)
     let q1463 := Cash.Proof.node q1439 q1461
     have q1464 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1439 q1461) (@Cash.Proof.aj ℝ q9 q1463 q1409)
     let q1465 := Cash.Proof.node q1463 q1409
     have q1466 := Cash.Proof.left0 _ _ _ _ _ q1464 (@Cash.Proof.aj ℝ q9 q1465 q1435)
     let q1467 := Cash.Proof.node q1460 q1443
     have q1468 := @Cash.Proof.aj ℝ q9 q1467 (Cash.Proof.node q1465 q1435)
     have q1469 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q1443 q1460) q1466 q1468
     have q1470 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1445 (Cash.Proof.heqMul _ _ _ q1457 q1462) q1469
     let q1471 := Cash.Proof.node q1467 q1359
     have q1472 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q1359 q1467) (@Cash.Proof.aj ℝ q9 q613 q1471)
     let q1473 := Cash.Proof.node q1370 (Cash.Proof.node q1279 q1278)
     let q1474 := Cash.Proof.node q1473 q1463
     have q1475 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1473 q1463) (@Cash.Proof.aj ℝ q9 q1474 q1409)
     let q1476 := Cash.Proof.node q1474 q1409
     have q1477 := Cash.Proof.right0 _ _ _ _ _ q1475 (@Cash.Proof.aj ℝ q9 q1476 q1435)
     have q1478 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q613 q1471) (Cash.Proof.node q1476 q1435)
     have q1480 := @Cash.Proof.aLeaf ℝ q9 q743 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1481 := @Cash.Proof.cLeaf ℝ q9 q743 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1482 := Cash.Proof.pre (Cash.L.Lg q337) 1 Cash.Proof.eps
     let q1483 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1482
     have q1484 := Cash.Proof.left0 _ _ _ _ _ q1481 (@Cash.Proof.azl ℝ q9 q1483)
     have q1485 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q339) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q337) q399 q1480 q1484
     have q1486 := @Cash.Proof.cLeaf ℝ q9 q1482 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1487 := Cash.Proof.both _ _ _ _ _ _ _ q1481 q1486 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1488 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q743) rfl
     have q1489 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1482) rfl
     let q1490 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1482
     have q1491 := Cash.Proof.mulL _ _ _ _ _ _ q1488 q1489 (@Cash.Proof.aj ℝ q9 q744 q1490)
     have q1492 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1491 (Cash.L.negD _ _ 4 q1487 (Cash.L.packD _ _ q1485))
     have q1493 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q744 q1490) Cash.Proof.Kind.eq q1492
     have q1494 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 799999984, 0⟩) (⟨0, 799999984, 0⟩) (@Cash.Proof.epsR ℝ q9 q743) rfl
     have q1495 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 799999984, 0⟩) (⟨399999992, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1482) rfl
     let q1496 := Cash.Proof.leaf ⟨0, 799999984, 0⟩ q743
     let q1497 := Cash.Proof.leaf ⟨399999992, 0, 0⟩ q1482
     have q1498 := Cash.Proof.mulL _ _ _ _ _ _ q1494 q1495 (@Cash.Proof.aj ℝ q9 q1496 q1497)
     have q1499 := @Cash.Proof.aLeaf ℝ q9 q1387 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1500 := @Cash.Proof.cLeaf ℝ q9 q1387 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     let q1501 := Cash.Proof.pre (Cash.L.Lg q279) 1 Cash.Proof.eps
     let q1502 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1501
     have q1503 := Cash.Proof.left0 _ _ _ _ _ q1500 (@Cash.Proof.azl ℝ q9 q1502)
     have q1504 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q281) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q279) q552 q1499 q1503
     have q1505 := @Cash.Proof.cLeaf ℝ q9 q1501 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1506 := Cash.Proof.both _ _ _ _ _ _ _ q1500 q1505 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1507 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1387) rfl
     have q1508 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1501) rfl
     have q1509 := Cash.Proof.mulL _ _ _ _ _ _ q1507 q1508 (@Cash.Proof.aj ℝ _ q1392 _)
     have q1510 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1509 (Cash.L.negD _ _ 4 q1506 (Cash.L.packD _ _ q1504))
     have q1511 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1392 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1501)) Cash.Proof.Kind.eq q1510
     have q1512 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q9 q1387) rfl
     have q1513 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1501) rfl
     have q1514 := Cash.Proof.mulL _ _ _ _ _ _ q1512 q1513 (@Cash.Proof.aj ℝ _ _ _)
     have q1515 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1493 q1498) (Cash.Proof.heqMul _ _ _ q1511 q1514) (@Cash.Proof.left1 ℝ _ q1496 q1497 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1497 _ _ (@Cash.Proof.aj ℝ _ q1497 _)
       (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ q1496 _))
     let q1517 := Cash.Proof.node (Cash.Proof.node q429 q786) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1065)
     have q1518 := @Cash.Proof.cLeaf ℝ q9 q785 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1519 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q422) (Cash.Proof.leaf ⟨0, 1, 0⟩ q785) q429 q786 Cash.Proof.z Cash.Proof.z Cash.Proof.z q423 q1518 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1520 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1065)
     have q1521 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q323) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q329) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q321) q445 (@Cash.Proof.ajs ℝ q9 q786 q429)
       (Cash.Proof.left0 _ _ _ _ _ q1519 q1520)
     have q1522 := @Cash.L.weaken ℝ _ q321 1 3 rfl (Cash.L.refute _ _ q447)
     have q1523 := @Cash.Proof.cLeaf ℝ q9 q1065 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1524 := @Cash.Proof.cLeaf ℝ q9 q785 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1525 := @Cash.Proof.both ℝ _ q429 q786 (Cash.Proof.leaf ⟨0, 1, 0⟩ q422) (Cash.Proof.leaf ⟨0, 1, 0⟩ q785) Cash.Proof.z Cash.Proof.z Cash.Proof.z q427 q1524 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1526 := Cash.Proof.both _ _ _ _ _ _ _ q1525 q1523 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1528 := fun (q1516 : Cash.L.D q1517 3) => Cash.L.orClash _ _ _ _ q1521 q1522 (Cash.L.negD _ _ _ q1526 q1516)
     have q1529 := @Cash.L.unpackD ℝ q9 q1517 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1528)
     have q1530 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1065) rfl
     have q1531 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q9 q422) rfl
     have q1532 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q9 q785) rfl
     let q1533 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q422
     let q1534 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q785
     have q1535 := Cash.Proof.mulL _ _ _ _ _ _ q1531 q1532 (@Cash.Proof.aj ℝ q9 q1533 q1534)
     let q1536 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q1065
     have q1537 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1533 q1534) q1536
     have q1538 := Cash.Proof.heqMul _ _ _ q1529 (Cash.Proof.mulL _ _ _ _ _ _ q1535 q1530 q1537)
     have q1539 := @Cash.Proof.aLeaf ℝ q9 q258 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1540 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1541 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1231)
     have q1542 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q291) q528 q1539 (Cash.Proof.left0 _ _ _ _ _ q1540 q1541)
     have q1543 := @Cash.Proof.cLeaf ℝ q9 q1231 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1544 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q258) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1231) (Cash.Proof.leaf ⟨2, 0, 0⟩ q258) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1231) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1540 q1543
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1545 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q1546 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1231) rfl
     let q1547 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1231
     have q1548 := Cash.Proof.mulL _ _ _ _ _ _ q1545 q1546 (@Cash.Proof.aj ℝ q9 q259 q1547)
     have q1549 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1548 (Cash.L.negD _ _ 4 q1544 (Cash.L.packD _ _ q1542))
     have q1550 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q259 q1547) Cash.Proof.Kind.eq q1549
     have q1551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q1552 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1231) rfl
     let q1553 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q1231
     have q1554 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 8192, 0⟩ q258) q1553
     have q1555 := Cash.Proof.heqMul _ _ _ q1550 (Cash.Proof.mulL _ _ _ _ _ _ q1551 q1552 q1554)
     have q1556 := @Cash.Proof.aLeaf ℝ q9 q1413 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1557 := @Cash.Proof.cLeaf ℝ q9 q1413 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1558 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1413) q1389 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1413) Cash.Proof.z q1389 q1557 (@Cash.Proof.azl ℝ q9 q1389)
     have q1559 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q285) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q283) q544 q1556 q1558
     have q1560 := Cash.Proof.both _ _ _ _ _ _ _ q1557 q1398 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1561 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1413) rfl
     have q1562 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1388) rfl
     have q1563 := Cash.Proof.mulL _ _ _ _ _ _ q1561 q1562 (@Cash.Proof.aj ℝ _ q1418 _)
     have q1564 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1563 (Cash.L.negD _ _ 4 q1560 (Cash.L.packD _ _ q1559))
     have q1565 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1418 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1388)) Cash.Proof.Kind.eq q1564
     have q1566 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q9 q1413) rfl
     have q1567 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1388) rfl
     have q1568 := Cash.Proof.mulL _ _ _ _ _ _ q1566 q1567 (@Cash.Proof.aj ℝ _ _ _)
     have q1569 := Cash.Proof.hadd _ _ _ _ _ q1555 (Cash.Proof.heqMul _ _ _ q1565 q1568) (@Cash.Proof.left1 ℝ _ _ q1553 _ _ _ (@Cash.Proof.right1 ℝ _ _ _ q1553 _ _ (@Cash.Proof.aj ℝ _ q1553 _) (@Cash.Proof.aj ℝ _ _ _))
       (@Cash.Proof.aj ℝ _ _ _))
     have q1570 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1538 q1569 (@Cash.Proof.both ℝ _ _ q1536 _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1533 q1534 _ _ _ (@Cash.Proof.aj ℝ _ q1534 _) (@Cash.Proof.aj ℝ _ q1533 _))
       (@Cash.Proof.right1 ℝ _ _ _ q1536 _ _ (@Cash.Proof.aj ℝ _ q1536 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
     let q1572 := Cash.Proof.node q259 (Cash.Proof.node q1502 (Cash.Proof.leaf ⟨0, 1, 0⟩ q753))
     have q1573 := @Cash.Proof.cLeaf ℝ q9 q1501 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1574 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q753)
     have q1575 := Cash.Proof.both _ _ _ _ _ _ _ q263 (Cash.Proof.left0 _ _ _ _ _ q1573 q1574) q1574
     have q1576 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q279) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q257) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q277) q556
       (@Cash.Proof.ajs ℝ q9 q1502 q259) q1575
     have q1577 := @Cash.L.weaken ℝ _ q277 1 3 rfl (Cash.L.refute _ _ q558)
     have q1578 := @Cash.Proof.cLeaf ℝ q9 q753 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q1579 := @Cash.Proof.both ℝ _ q1502 (Cash.Proof.leaf ⟨0, 1, 0⟩ q753) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1501) (Cash.Proof.leaf ⟨1, 0, 0⟩ q753) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1505 q1578 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1580 := Cash.Proof.both _ _ _ _ _ _ _ q576 q1579 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1582 := fun (q1571 : Cash.L.D q1572 3) => Cash.L.orClash _ _ _ _ q1576 q1577 (Cash.L.negD _ _ _ q1580 q1571)
     have q1583 := @Cash.L.unpackD ℝ q9 q1572 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1582)
     have q1584 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q9 q258) rfl
     have q1585 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 256, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q9 q1501) rfl
     have q1586 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q753) rfl
     let q1587 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1501
     let q1588 := Cash.Proof.leaf ⟨256, 0, 0⟩ q753
     have q1589 := Cash.Proof.mulL _ _ _ _ _ _ q1585 q1586 (@Cash.Proof.aj ℝ q9 q1587 q1588)
     have q1590 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨0, 256, 0⟩ q258) (Cash.Proof.node q1587 q1588)
     have q1591 := Cash.Proof.heqMul _ _ _ q1583 (Cash.Proof.mulL _ _ _ _ _ _ q1584 q1589 q1590)
     have q1592 := @Cash.Proof.aLeaf ℝ q9 q258 (⟨0, 8192, 0⟩) (⟨0, 256, 0⟩) (⟨0, 8448, 0⟩) rfl
     let q1593 := Cash.Proof.leaf ⟨0, 8448, 0⟩ q258
     have q1594 := Cash.Proof.left1 _ _ _ _ _ q1592 (@Cash.Proof.aj ℝ q9 q1534 q1593)
     let q1595 := Cash.Proof.node q1534 q1593
     have q1596 := Cash.Proof.left1 _ _ _ _ _ q1594 (@Cash.Proof.aj ℝ q9 q1533 q1595)
     let q1597 := Cash.Proof.node q1536 (Cash.Proof.node q1553 (Cash.Proof.leaf ⟨512, 0, 0⟩ q1388))
     let q1598 := Cash.Proof.node q1597 q1588
     have q1599 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1597 q1588) (@Cash.Proof.aj ℝ q9 q1587 q1598)
     let q1600 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1413
     let q1601 := Cash.Proof.node q1587 q1598
     have q1602 := Cash.Proof.left1 _ _ _ _ _ q1599 (@Cash.Proof.aj ℝ q9 q1600 q1601)
     have q1603 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1533 q1595) (Cash.Proof.node q1600 q1601)
     have q1604 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1570 q1591 (Cash.Proof.both _ _ _ _ _ _ _ q1596 q1602 q1603)
     let q1605 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1387
     have q1606 := @Cash.Proof.cLeaf ℝ q9 q1501 (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) rfl
     have q1607 := @Cash.Proof.left1 ℝ _ q1497 (Cash.Proof.leaf ⟨256, 0, 0⟩ q1501) q1587 Cash.Proof.z q1497 q1606 (@Cash.Proof.azr ℝ q9 q1497)
     have q1608 := Cash.Proof.right0 _ _ _ _ _ q1607 (@Cash.Proof.aj ℝ q9 q1497 q1598)
     let q1609 := Cash.Proof.node q1605 q1600
     let q1610 := Cash.Proof.node q1497 q1598
     have q1611 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1605 q1600) q1608 (@Cash.Proof.aj ℝ q9 q1609 q1610)
     let q1612 := Cash.Proof.node q1496 q1534
     have q1613 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1496 q1534) (@Cash.Proof.aj ℝ q9 q1612 q1593)
     let q1614 := Cash.Proof.node q1612 q1593
     have q1615 := Cash.Proof.right1 _ _ _ _ _ q1613 (@Cash.Proof.aj ℝ q9 q1533 q1614)
     have q1616 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1533 q1614) (Cash.Proof.node q1609 q1610)
     have q1617 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1515 q1604 (Cash.Proof.both _ _ _ _ _ _ _ q1615 q1611 q1616)
     have q1618 := @Cash.Proof.aLeaf ℝ q9 q258 (⟨0, 1536, 0⟩) (⟨0, 8448, 0⟩) (⟨0, 9984, 0⟩) rfl
     let q1619 := Cash.Proof.node q1534 q1460
     have q1620 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q1460 q1534) (@Cash.Proof.aj ℝ q9 q1496 q1619)
     let q1621 := Cash.Proof.node q1496 q1619
     let q1622 := Cash.Proof.leaf ⟨0, 9984, 0⟩ q258
     have q1623 := Cash.Proof.both _ _ _ _ _ _ _ q1620 q1618 (@Cash.Proof.aj ℝ q9 q1621 q1622)
     let q1624 := Cash.Proof.node q1621 q1622
     have q1625 := Cash.Proof.left0 _ _ _ _ _ q1623 (@Cash.Proof.aj ℝ q9 q1624 q1359)
     let q1626 := Cash.Proof.node q613 q1533
     have q1627 := @Cash.Proof.aj ℝ q9 q1626 (Cash.Proof.node q1624 q1359)
     have q1628 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q613 q1533) q1625 q1627
     have q1629 := @Cash.Proof.cLeaf ℝ q9 q1387 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
     have q1630 := @Cash.Proof.cLeaf ℝ q9 q1413 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
     have q1631 := Cash.Proof.both _ _ _ _ _ _ _ q1629 q1630 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1632 := @Cash.Proof.left0 ℝ _ q1439 q1461 q1609 Cash.Proof.z q1461 q1631 (@Cash.Proof.azl ℝ q9 q1461)
     let q1633 := Cash.Proof.node q1473 q1461
     have q1634 := @Cash.Proof.left1 ℝ _ q1473 q1463 q1609 q1461 q1633 q1632 (@Cash.Proof.aj ℝ q9 q1473 q1461)
     have q1635 := @Cash.Proof.cLeaf ℝ q9 q1388 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
     have q1636 := @Cash.Proof.right1 ℝ _ q1553 (Cash.Proof.leaf ⟨512, 0, 0⟩ q1388) q1409 Cash.Proof.z q1553 q1635 (@Cash.Proof.azr ℝ q9 q1553)
     have q1637 := Cash.Proof.right1 _ _ _ _ _ q1636 (@Cash.Proof.aj ℝ q9 q1536 q1553)
     let q1638 := Cash.Proof.node q1536 q1553
     have q1639 := Cash.Proof.right0 _ _ _ _ _ q1637 (@Cash.Proof.aj ℝ q9 q1638 q1588)
     let q1640 := Cash.Proof.node q1638 q1588
     have q1641 := Cash.Proof.right1 _ _ _ _ _ q1639 (@Cash.Proof.aj ℝ q9 q1497 q1640)
     have q1642 := Cash.Proof.both _ _ _ _ _ _ _ q1634 q1641 (@Cash.Proof.aj ℝ _ q1633 _)
     have q1643 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1633 (Cash.Proof.node q1497 q1640)) q1435
     have q1644 := Cash.Proof.both _ _ _ _ _ _ _ q1628 (Cash.Proof.left0 _ _ _ _ _ q1642 q1643) (@Cash.Proof.aj ℝ _ _ _)
     have q1646 := @Cash.Proof.aLeaf ℝ q9 q1482 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1647 := @Cash.Proof.cLeaf ℝ q9 q1482 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1648 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q858)
     have q1649 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q337) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q335) q403 q1646 (Cash.Proof.left0 _ _ _ _ _ q1647 q1648)
     have q1650 := @Cash.Proof.cLeaf ℝ q9 q858 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1651 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1482) (Cash.Proof.leaf ⟨1, 0, 0⟩ q858) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1482) (Cash.Proof.leaf ⟨0, 1, 0⟩ q858) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1647 q1650
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1652 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1482) rfl
     have q1653 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q858) rfl
     let q1654 := Cash.Proof.leaf ⟨0, 1, 1⟩ q858
     have q1655 := Cash.Proof.mulL _ _ _ _ _ _ q1652 q1653 (@Cash.Proof.aj ℝ q9 q1483 q1654)
     have q1656 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1655 (Cash.L.negD _ _ 4 q1651 (Cash.L.packD _ _ q1649))
     have q1657 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1483 q1654) Cash.Proof.Kind.eq q1656
     have q1658 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 399999992, 0⟩) (⟨0, 399999992, 0⟩) (@Cash.Proof.epsR ℝ q9 q1482) rfl
     have q1659 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 399999992, 0⟩) (⟨199999996, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q858) rfl
     let q1660 := Cash.Proof.leaf ⟨0, 399999992, 0⟩ q1482
     let q1661 := Cash.Proof.leaf ⟨199999996, 0, 0⟩ q858
     have q1662 := Cash.Proof.mulL _ _ _ _ _ _ q1658 q1659 (@Cash.Proof.aj ℝ q9 q1660 q1661)
     have q1663 := @Cash.Proof.aLeaf ℝ q9 q1234 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1664 := @Cash.Proof.cLeaf ℝ q9 q1234 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1665 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1234) q1415 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1234) Cash.Proof.z q1415 q1664 (@Cash.Proof.azl ℝ q9 q1415)
     have q1666 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q289) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q287) q536 q1663 q1665
     have q1667 := Cash.Proof.both _ _ _ _ _ _ _ q1664 q1424 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1668 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1234) rfl
     have q1669 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1414) rfl
     let q1670 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1414
     have q1671 := Cash.Proof.mulL _ _ _ _ _ _ q1668 q1669 (@Cash.Proof.aj ℝ q9 q1235 q1670)
     have q1672 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1671 (Cash.L.negD _ _ 4 q1667 (Cash.L.packD _ _ q1666))
     have q1673 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1235 q1670) Cash.Proof.Kind.eq q1672
     have q1674 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q9 q1234) rfl
     have q1675 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1414) rfl
     let q1676 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q1234
     let q1677 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1414
     have q1678 := Cash.Proof.mulL _ _ _ _ _ _ q1674 q1675 (@Cash.Proof.aj ℝ q9 q1676 q1677)
     have q1679 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1657 q1662) (Cash.Proof.heqMul _ _ _ q1673 q1678) (@Cash.Proof.right1 ℝ _ q1676 q1677 _ _ _ (@Cash.Proof.left1 ℝ _ q1660 q1661 q1677 _ _ (@Cash.Proof.aj ℝ _ q1661 q1677)
       (@Cash.Proof.aj ℝ _ q1660 _)) (@Cash.Proof.aj ℝ _ q1676 _))
     let q1680 := Cash.Proof.pre (Cash.L.Lg q309) 1 Cash.Proof.eps
     have q1681 := @Cash.Proof.aLeaf ℝ q9 q1680 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1682 := @Cash.Proof.cLeaf ℝ q9 q1680 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1683 := @Cash.Proof.azr ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q976)
     have q1684 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q309) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q307) q473 q1681 (Cash.Proof.left1 _ _ _ _ _ q1682 q1683)
     have q1685 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨320000, 0, 0⟩) (⟨320000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q976) rfl
     have q1686 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨320000, 0, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q9 q1680) (@Eq.refl Bool true)
     let q1687 := Cash.Proof.leaf ⟨320000, 0, 0⟩ q976
     let q1688 := Cash.Proof.leaf ⟨0, 640000, 0⟩ q1680
     have q1689 := Cash.Proof.mulL _ _ _ _ _ _ q1685 q1686 (@Cash.Proof.aj ℝ q9 q1687 q1688)
     have q1690 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1684)) q1689
     let q1691 := Cash.Proof.node q1661 q1677
     let q1692 := Cash.Proof.node q1691 q1687
     have q1693 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1691 q1687) (@Cash.Proof.aj ℝ q9 q1692 q1688)
     let q1694 := Cash.Proof.node q1692 q1688
     have q1695 := Cash.Proof.left1 _ _ _ _ _ q1693 (@Cash.Proof.aj ℝ q9 q1660 q1694)
     have q1696 := @Cash.Proof.aj ℝ q9 q1676 (Cash.Proof.node q1660 q1694)
     have q1697 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1679 q1690 (Cash.Proof.left1 _ _ _ _ _ q1695 q1696)
     have q1698 := @Cash.Proof.aLeaf ℝ q9 q1301 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1699 := @Cash.Proof.cLeaf ℝ q9 q1301 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1700 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1037)
     have q1701 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q303) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q301) q485 q1698 (Cash.Proof.left0 _ _ _ _ _ q1699 q1700)
     have q1702 := @Cash.Proof.cLeaf ℝ q9 q1037 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1703 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1301) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1037) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1301) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1037) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1699 q1702
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1704 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1301) rfl
     have q1705 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1037) rfl
     let q1706 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1037
     have q1707 := Cash.Proof.mulL _ _ _ _ _ _ q1704 q1705 (@Cash.Proof.aj ℝ q9 q1305 q1706)
     have q1708 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1707 (Cash.L.negD _ _ 4 q1703 (Cash.L.packD _ _ q1701))
     have q1709 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q1305 q1706) Cash.Proof.Kind.eq q1708
     have q1710 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q9 q1301) rfl
     have q1711 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 160000, 0⟩) (⟨80000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1037) rfl
     let q1712 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q1301
     let q1713 := Cash.Proof.leaf ⟨80000, 0, 0⟩ q1037
     have q1714 := Cash.Proof.mulL _ _ _ _ _ _ q1710 q1711 (@Cash.Proof.aj ℝ q9 q1712 q1713)
     let q1715 := Cash.Proof.node q1692 q1713
     have q1716 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1692 q1713) (@Cash.Proof.aj ℝ q9 q1715 q1688)
     let q1717 := Cash.Proof.node q1715 q1688
     have q1718 := Cash.Proof.left1 _ _ _ _ _ q1716 (@Cash.Proof.aj ℝ q9 q1660 q1717)
     have q1719 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1676 q1712) (Cash.Proof.node q1660 q1717)
     have q1720 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1676 q1712) q1718 q1719
     have q1721 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1697 (Cash.Proof.heqMul _ _ _ q1709 q1714) q1720
     have q1722 := @Cash.Proof.aLeaf ℝ q9 q917 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1723 := @Cash.Proof.cLeaf ℝ q9 q917 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q1724 := @Cash.Proof.azl ℝ q9 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1680)
     have q1725 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q311) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q309) q469 q1722 (Cash.Proof.left0 _ _ _ _ _ q1723 q1724)
     have q1726 := @Cash.Proof.cLeaf ℝ q9 q1680 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q1727 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q917) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1680) (Cash.Proof.leaf ⟨2, 0, 0⟩ q917) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1680) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1723 q1726
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1728 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q917) rfl
     have q1729 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q9 q1680) rfl
     let q1730 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1680
     have q1731 := Cash.Proof.mulL _ _ _ _ _ _ q1728 q1729 (@Cash.Proof.aj ℝ q9 q918 q1730)
     have q1732 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q9 (⟨1, 0, 1⟩) rfl) q1731 (Cash.L.negD _ _ 4 q1727 (Cash.L.packD _ _ q1725))
     have q1733 := @Cash.L.unpackD ℝ q9 (Cash.Proof.node q918 q1730) Cash.Proof.Kind.eq q1732
     have q1734 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) (@Cash.Proof.epsR ℝ q9 q917) rfl
     have q1735 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ q9 q1680) rfl
     let q1736 := Cash.Proof.leaf ⟨0, 1280000, 0⟩ q917
     have q1737 := @Cash.Proof.aj ℝ q9 q1736 (Cash.Proof.leaf ⟨640000, 0, 0⟩ q1680)
     have q1738 := Cash.Proof.heqMul _ _ _ q1733 (Cash.Proof.mulL _ _ _ _ _ _ q1734 q1735 q1737)
     have q1740 := Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q139 (@Cash.L.topD ℝ q9 q32)
     let q1743 := Cash.Proof.leaf ⟨0, 1, 0⟩ q145
     have q1746 := @Cash.Proof.cLeaf ℝ q9 q1680 (⟨0, 640000, 0⟩) (⟨640000, 0, 0⟩) rfl
     have q1747 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨640000, 0, 0⟩ q1680) q148 q1688 Cash.Proof.z q148 q1746 (@Cash.Proof.azl ℝ q9 q148)
     have q1748 := Cash.Proof.left1 _ _ _ _ _ q1747 (@Cash.Proof.aj ℝ q9 q1715 q148)
     let q1749 := Cash.Proof.node q1715 q148
     have q1750 := Cash.Proof.left1 _ _ _ _ _ q1748 (@Cash.Proof.aj ℝ q9 q1660 q1749)
     let q1751 := Cash.Proof.node q1743 q1712
     have q1752 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q9 q1712 q1743) (@Cash.Proof.aj ℝ q9 q1676 q1751)
     let q1753 := Cash.Proof.node q1676 q1751
     let q1754 := Cash.Proof.node q1660 q1749
     have q1755 := Cash.Proof.both _ _ _ _ _ _ _ q1752 q1750 (@Cash.Proof.aj ℝ q9 q1753 q1754)
     have q1756 := @Cash.Proof.aj ℝ q9 q1736 (Cash.Proof.node q1753 q1754)
     let q1758 := Cash.Proof.node q1622 q1736
     have q1759 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1622 q1736) (@Cash.Proof.aj ℝ q9 q1621 q1758)
     let q1760 := Cash.Proof.node q1621 q1758
     have q1761 := Cash.Proof.left0 _ _ _ _ _ q1759 (@Cash.Proof.aj ℝ q9 q1760 q1359)
     have q1762 := @Cash.Proof.aj ℝ q9 q1626 (Cash.Proof.node q1760 q1359)
     have q1763 := @Cash.Proof.cLeaf ℝ q9 q1414 (⟨0, 1024, 0⟩) (⟨1024, 0, 0⟩) rfl
     have q1764 := @Cash.Proof.right1 ℝ _ q1661 q1677 q1435 Cash.Proof.z q1661 q1763 (@Cash.Proof.azr ℝ q9 q1661)
     let q1765 := Cash.Proof.node q1661 q1687
     have q1766 := @Cash.Proof.right0 ℝ _ q1691 q1687 q1435 q1661 q1765 q1764 (@Cash.Proof.aj ℝ q9 q1661 q1687)
     have q1767 := Cash.Proof.right0 _ _ _ _ _ q1766 (@Cash.Proof.aj ℝ q9 q1765 q1713)
     let q1768 := Cash.Proof.node q1765 q1713
     have q1769 := Cash.Proof.right0 _ _ _ _ _ q1767 (@Cash.Proof.aj ℝ q9 q1768 q148)
     have q1770 := @Cash.Proof.cLeaf ℝ q9 q1482 (⟨399999992, 0, 0⟩) (⟨0, 399999992, 0⟩) rfl
     have q1771 := @Cash.Proof.left0 ℝ _ q1497 q1640 q1660 Cash.Proof.z q1640 q1770 (@Cash.Proof.azl ℝ q9 q1640)
     let q1772 := Cash.Proof.node q1633 q1640
     have q1773 := @Cash.Proof.left1 ℝ _ q1633 (Cash.Proof.node q1497 q1640) q1660 q1640 q1772 q1771 (@Cash.Proof.aj ℝ q9 q1633 q1640)
     let q1774 := Cash.Proof.node q1768 q148
     have q1775 := Cash.Proof.both _ _ _ _ _ _ _ q1773 q1769 (@Cash.Proof.aj ℝ q9 q1772 q1774)
     have q1776 := @Cash.Proof.aj ℝ q9 q1753 (Cash.Proof.node q1772 q1774)
     have q1777 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1761 q1762) (Cash.Proof.right1 _ _ _ _ _ q1775 q1776) (@Cash.Proof.aj ℝ _ _ _)
     have q1779 := @Cash.Proof.aLeaf ℝ q9 q422 (⟨0, 160000, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10400000, 0⟩) rfl
     have q1780 := Cash.Proof.right1 _ _ _ _ _ q1779 (@Cash.Proof.aj ℝ _ q613 _)
     let q1781 := Cash.Proof.node q613 (Cash.Proof.leaf ⟨0, 10400000, 0⟩ q422)
     have q1782 := Cash.Proof.left1 _ _ _ _ _ q1780 (@Cash.Proof.aj ℝ q9 q1346 q1781)
     let q1783 := Cash.Proof.node q1320 q615
     have q1784 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q9 q1320 q615) (@Cash.Proof.aj ℝ q9 q1783 q70)
     let q1785 := Cash.Proof.node q1783 q70
     have q1786 := Cash.Proof.right1 _ _ _ _ _ q1784 (@Cash.Proof.aj ℝ q9 q1760 q1785)
     have q1787 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1346 q1781) (Cash.Proof.node q1760 q1785)
     have q1788 := @Cash.Proof.cLeaf ℝ q9 q1234 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
     have q1789 := @Cash.Proof.left0 ℝ _ q1240 q1245 q1676 Cash.Proof.z q1245 q1788 (@Cash.Proof.azl ℝ q9 q1245)
     have q1790 := @Cash.Proof.aj ℝ q9 (Cash.Proof.leaf ⟨11277876874627693287447, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1245
     have q1791 := @Cash.Proof.cLeaf ℝ q9 q1301 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
     have q1792 := Cash.Proof.both _ _ _ _ _ _ _ q151 q1791 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1793 := @Cash.Proof.left1 ℝ _ q64 (Cash.Proof.node q154 q1322) q1751 Cash.Proof.z q64 q1792 (@Cash.Proof.azr ℝ q9 q64)
     let q1794 := Cash.Proof.node (Cash.Proof.leaf ⟨11277876874627693287447, 0, 2550⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1245
     have q1795 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1789 q1790) q1793 (@Cash.Proof.aj ℝ q9 q1794 q64)
     have q1796 := @Cash.Proof.aj ℝ q9 q1213 (Cash.Proof.node q1794 q64)
     have q1797 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.both ℝ _ q1247 q1275 q1370 _ _ _ _ q1257 q1282 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) (@Cash.Proof.azl ℝ q9 q1461)
     have q1798 := @Cash.Proof.cLeaf ℝ q9 q1231 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
     have q1799 := @Cash.Proof.right1 ℝ _ q1536 q1553 q1241 Cash.Proof.z q1536 q1798 (@Cash.Proof.azr ℝ q9 q1536)
     let q1800 := Cash.Proof.node q1536 q1588
     have q1801 := @Cash.Proof.right0 ℝ _ q1638 q1588 q1241 q1536 q1800 q1799 (@Cash.Proof.aj ℝ q9 q1536 q1588)
     have q1802 := Cash.Proof.both _ _ _ _ _ _ _ q1797 q1801 (@Cash.Proof.aj ℝ q9 q1461 q1800)
     have q1803 := @Cash.Proof.right1 ℝ _ q1768 q148 q155 Cash.Proof.z q1768 q152 (@Cash.Proof.azr ℝ q9 q1768)
     have q1804 := @Cash.Proof.aj ℝ q9 (Cash.Proof.node q1461 q1800) q1768
     have q1805 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1795 q1796) (Cash.Proof.both _ _ _ _ _ _ _ q1802 q1803 q1804) (@Cash.Proof.aj ℝ _ _ _)
     have q1806 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1782 q1786 q1787) q1805 (@Cash.Proof.aj ℝ _ _ _)
     have q1808 := @Cash.Proof.cLeaf ℝ q9 Cash.Proof.eps (⟨390861427601769957604940872473, 0, 127549999999⟩) (⟨0, 390861427601769957604940872473, 127549999999⟩) rfl
     have q1809 := @Cash.Proof.cLeaf ℝ q9 q245 (⟨8, 0, 0⟩) (⟨0, 8, 0⟩) rfl
     have q1810 := @Cash.Proof.both ℝ _ q204 q251 q1269 q1212 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1027 q1809 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1811 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨390861427601769957604940872473, 0, 127549999999⟩ Cash.Proof.eps) q605 (Cash.Proof.leaf
       ⟨0, 390861427601769957604940872473, 127549999999⟩ Cash.Proof.eps) q1343 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1808 q1810 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1812 := @Cash.Proof.cLeaf ℝ q9 q422 (⟨10400000, 0, 0⟩) (⟨0, 10400000, 0⟩) rfl
     have q1813 := Cash.Proof.both _ _ _ _ _ _ _ q1372 q1812 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1814 := Cash.Proof.both _ _ _ _ _ _ _ q1811 q1813 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1815 := @Cash.Proof.cLeaf ℝ q9 q743 (⟨799999984, 0, 0⟩) (⟨0, 799999984, 0⟩) rfl
     have q1816 := @Cash.Proof.cLeaf ℝ q9 q785 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
     have q1817 := @Cash.Proof.cLeaf ℝ q9 q811 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
     have q1818 := @Cash.Proof.left1 ℝ _ q1126 q826 q1460 Cash.Proof.z q1126 q1817 (@Cash.Proof.azr ℝ q9 q1126)
     have q1819 := @Cash.Proof.both ℝ _ q791 q1128 q1534 q1460 Cash.Proof.z q1126 q1126 q1816 q1818 (@Cash.Proof.azl ℝ q9 q1126)
     have q1820 := @Cash.Proof.both ℝ _ q749 q1130 q1496 q1619 Cash.Proof.z q1126 q1126 q1815 q1819 (@Cash.Proof.azl ℝ q9 q1126)
     have q1821 := @Cash.Proof.cLeaf ℝ q9 q258 (⟨9984, 0, 0⟩) (⟨0, 9984, 0⟩) rfl
     have q1822 := @Cash.Proof.cLeaf ℝ q9 q917 (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
     have q1823 := @Cash.Proof.both ℝ _ q1174 q923 q1622 q1736 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1821 q1822 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1824 := @Cash.Proof.both ℝ _ q1177 q1178 q1621 q1758 q1126 Cash.Proof.z q1126 q1820 q1823 (@Cash.Proof.azr ℝ q9 q1126)
     have q1825 := @Cash.Proof.cLeaf ℝ q9 q979 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
     have q1826 := @Cash.Proof.both ℝ _ q985 q617 q1320 q615 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1825 q1357 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1827 := @Cash.Proof.both ℝ _ q1183 q68 q1783 q70 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1826 q66 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1828 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1177 q1178) q1185 q1760 q1785 q1126 Cash.Proof.z q1126 q1824 q1827 (@Cash.Proof.azr ℝ q9 q1126)
     have q1829 := Cash.Proof.both _ _ _ _ _ _ _ q1814 q1828 (@Cash.Proof.azl ℝ q9 q1126)
     have q1830 := @Cash.Proof.cLeaf ℝ q9 q226 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
     have q1831 := @Cash.Proof.cLeaf ℝ q9 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 11277876874627693287447, 2550⟩) (⟨11277876874627693287447, 0, 2550⟩) rfl
     have q1832 := Cash.Proof.right0 _ _ _ _ _ q1831 (@Cash.Proof.azl ℝ q9 q1245)
     have q1833 := Cash.Proof.both _ _ _ _ _ _ _ q1832 q67 (@Cash.Proof.azr ℝ q9 q1245)
     have q1834 := Cash.Proof.both _ _ _ _ _ _ _ q1830 q1833 (@Cash.Proof.azl ℝ q9 q1245)
     have q1835 := @Cash.Proof.cLeaf ℝ q9 q211 (⟨0, 32, 0⟩) (⟨32, 0, 0⟩) rfl
     have q1836 := @Cash.Proof.cLeaf ℝ q9 q1065 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
     have q1837 := @Cash.Proof.cLeaf ℝ q9 q753 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
     have q1838 := @Cash.Proof.both ℝ _ q1073 q762 q1536 q1588 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1836 q1837 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1839 := @Cash.Proof.both ℝ _ q220 q1154 q1461 q1800 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1835 q1838 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1840 := @Cash.Proof.cLeaf ℝ q9 q858 (⟨0, 199999996, 0⟩) (⟨199999996, 0, 0⟩) rfl
     have q1841 := @Cash.Proof.cLeaf ℝ q9 q976 (⟨0, 320000, 0⟩) (⟨320000, 0, 0⟩) rfl
     have q1842 := @Cash.Proof.both ℝ _ q866 q986 q1661 q1687 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1840 q1841 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1843 := @Cash.Proof.cLeaf ℝ q9 q1037 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
     have q1844 := @Cash.Proof.both ℝ _ q1152 q1045 q1765 q1713 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1842 q1843 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1845 := @Cash.Proof.both ℝ _ q1193 q1155 (Cash.Proof.node q1461 q1800) q1768 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1839 q1844 (@Cash.Proof.azl ℝ q9 Cash.Proof.z)
     have q1846 := Cash.Proof.both _ _ _ _ _ _ _ q1834 q1845 (@Cash.Proof.azr ℝ q9 q1245)
     have q1847 := Cash.Proof.both _ _ _ _ _ _ _ q1829 q1846 (@Cash.Proof.aj ℝ q9 q1126 q1245)
     have q1850 := fun (q1 : ¬q6 * q7 + 0 ≤ q2 * Stage.leak t.toStage) => have q134 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q133 (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q138 := (Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q9
       (⟨1, 0, 1⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q135 q136 q137) (Cash.L.packD _ _ q134) :); have q142 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q139 q140 q141) q138 :);
       have q158 := (fun (q30 : Cash.L.D q32 6) => have q150 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9 (⟨2, 0, 0⟩) rfl) q139 q30 :); (Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q124)
       (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q37) q144 q149 _ _ _ 7 q150 (Cash.L.refute _ _ q112) q142 (Cash.L.negD _ _ _ q153 (@Cash.L.topD ℝ q9 q156)) (@Eq.refl Bool true) :) :); have q160 := (fun (q26 : Cash.L.D q29 4) =>
       Cash.L.Product.conflict _ _ _ q25 _ _ _ q26 (@Cash.L.topD ℝ q9 q16) (Cash.L.refute _ _ q158) rfl :); have q165 := (Cash.L.intersect _ _ _ (Cash.L.refute _ _ q160) (Cash.L.refute _ _ q164) :); have q167 := (fun
       (q19 : Cash.L.D q16 6) => Cash.L.Product.conflict _ _ _ q25 _ _ _ q165 q19 (Cash.L.refute _ _ q158) rfl :); have q177 := (fun (q8 : Cash.L.D q18 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _
       (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q12) (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q16) (@Cash.Proof.left1 ℝ _ q12 _ q16 _ q12 (@Cash.Proof.cLeaf ℝ _ q15 _ _ rfl) (@Cash.Proof.azr ℝ _ q12))
       (@Cash.Proof.left1 ℝ _ q14 _ _ _ q14 (@Cash.Proof.cLeaf ℝ _ q17 _ _ rfl) (@Cash.Proof.azr ℝ _ q14)) _ _ 5 _ (@Cash.L.topD ℝ q9 q12) (Cash.L.refute _ _ q167) (Cash.L.packD _ _ q175) q8 rfl :);
       have q178 := (@Cash.L.unpackD ℝ q9 q18 Cash.Proof.Kind.ge (Cash.L.refute _ _ q177) :); have q1254 := (@Cash.L.weaken ℝ _ q32 1 3 rfl (Cash.L.refute _ _ q158) :); have q1255 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9
       (⟨2, 0, 0⟩) rfl) q139 q1254 :); have q1261 := (fun (q1244 : Cash.L.D q1248 3) => Cash.L.orClash _ _ _ _ q1253 q1255 (Cash.L.negD _ _ _ q1259 q1244) :); have q1262 := (@Cash.L.unpackD ℝ q9 q1248 Cash.Proof.Kind.eq
       (Cash.L.refute _ _ q1261) :); have q1263 := (Cash.Proof.hadd _ _ _ _ _ q1243 q1262 (@Cash.Proof.both ℝ _ q1240 q1241 q1245 _ _ _ _ (@Cash.Proof.aj ℝ _ q1240 q1245) (@Cash.Proof.right0 ℝ _ q1247 q155 q1241 _ _
       (@Cash.Proof.ajs ℝ _ q1241 q1247) (@Cash.Proof.aj ℝ _ _ q155)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1264 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q1227 q190 q1230) q1263
       (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1288 := (fun (q1286 : Cash.L.D (Cash.Proof.leaf ⟨1, 0, 0⟩
       (Cash.Proof.pre q2 1 Cash.Proof.eps)) 6) => Cash.L.Product.conflict _ _ _ q162 _ _ _ q1286 (Cash.L.refute _ _ q108) q165 rfl :); have q1296 := (fun (q1285 : Cash.L.D q37 6) => Cash.L.Product.conflict _ _ _ q39 _ _ _
       (Cash.L.refute _ _ q1288) (Cash.L.refute _ _ q1294) q1285 rfl :); have q1297 := (@Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q1296) :); have q1298 := (fun (q1271 : Cash.L.D q1276 3) =>
       Cash.L.orClash _ _ _ _ q1284 q1297 q1271 :); have q1299 := (@Cash.L.unpackD ℝ q9 q1276 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1298) :); have q1325 := (Cash.Proof.hadd _ _ _ _ _ q1299 q1324 (@Cash.Proof.right1 ℝ _ _ q1322 q1276 _ _
       (@Cash.Proof.left0 ℝ _ q154 q1275 q1322 _ _ (@Cash.Proof.aj ℝ _ q154 q1322) (@Cash.Proof.aj ℝ _ _ q1275)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1326 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q1270 q1325
       (@Cash.Proof.both ℝ _ q1269 q64 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q1319 q1320 q1269 _ _ (@Cash.Proof.aj ℝ _ q1269 q1319) (@Cash.Proof.aj ℝ _ _ q1320)) (@Cash.Proof.right0 ℝ _ _ q1275 q64 _ _ (@Cash.Proof.aj ℝ _ q64 _)
       (@Cash.Proof.aj ℝ _ _ q1275)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1342 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1264 q1326 (Cash.Proof.both _ _ _ _ _ _ _ q1340 q1335 q1341) :);
       have q1353 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1209 q1214) q1342 (Cash.Proof.both _ _ _ _ _ _ _ q1349 q1351 q1352) :); have q1377 := (Cash.L.posScaleD _ _ _ _ (@Cash.Proof.hpos ℝ q9
       (⟨2, 0, 0⟩) rfl) q1376 (@Cash.L.weaken ℝ _ q29 1 3 rfl q165) :); have q1383 := (fun (q1369 : Cash.L.D q1371 3) => Cash.L.orClash _ _ _ _ q1375 q1377 (Cash.L.negD _ _ _ q1381 q1369) :);
       have q1384 := (@Cash.L.unpackD ℝ q9 q1371 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1383) :); have q1385 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q1363 q1368) q1384 (@Cash.Proof.both ℝ _ q1359 q1279 q613 _ _ _ _
       (@Cash.Proof.ajs ℝ _ q1359 q613) (@Cash.Proof.right1 ℝ _ q1370 q1278 q1279 _ _ (@Cash.Proof.aj ℝ _ q1279 q1278) (@Cash.Proof.aj ℝ _ q1370 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
       have q1479 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1385 q1470 (Cash.Proof.both _ _ _ _ _ _ _ q1472 q1477 q1478) :);
       have q1645 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q1479 q1617 q1644 :); have q1742 := (fun (q1739 : Cash.L.D q156 5) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q124)
       (@Cash.L.linkAtom ℝ q9 Cash.L.Rules.realLaw q37) q144 q149 _ _ _ 6 q1740 (Cash.L.refute _ _ q1296) q142 (@Cash.L.negD ℝ _ q156 _ 5 q153 q1739) rfl :); have q1744 := (@Cash.L.unpackD ℝ q9
       (Cash.Proof.node q1743 q148) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q153 (Cash.L.refute _ _ q1742)) :); have q1745 := (Cash.Proof.hadd _ _ _ _ _ q1738 q1744 (@Cash.Proof.left1 ℝ _ q1736 _ _ _ _ (@Cash.Proof.right1 ℝ _ q1743 q148 _ _ _
       (@Cash.Proof.aj ℝ _ _ q148) (@Cash.Proof.aj ℝ _ q1743 _)) (@Cash.Proof.aj ℝ _ q1736 _)) :); have q1757 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1721 q1745 (Cash.Proof.right1 _ _ _ _ _ q1755 q1756) :);
       have q1778 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1645 q1757 q1777 :); have q1807 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1353 q1778 q1806 :);
       have q1848 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1197 q1807 q1847 :); have q1849 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q178 q1848 (@Cash.Proof.both ℝ _ q14 _ q1126 q1245 _ _ _ q799 q1249
       (@Cash.Proof.azl ℝ q9 Cash.Proof.z)) :); (Cash.Proof.hfalse q1849 :)
     exact Classical.byContradiction q1850)

set_option maxHeartbeats 4000000 in
lemma leak_small (t : Theater) : t.leak ≤ t.s^5 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := t.toDial
   let q3 := q2.toEnv
   let q4 := q3.s
   let q6 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   let q7 := Inv.Scale.H q2.I
   let q8 := Cash.Proof.pre q7 10000 Cash.Proof.eps
   let q9 := Cash.Proof.leaf ⟨1, 0, 0⟩ q8
   let q10 := Cash.Proof.pre (Cash.L.Lg q9) 1 Cash.Proof.eps
   let q11 := Cash.Proof.leaf ⟨1, 0, 0⟩ q10
   let q12 := q4⁻¹
   let q13 := Cash.Proof.pre (Real.log q12) 1 Cash.Proof.eps
   let q14 := Cash.Proof.leaf ⟨0, 1, 0⟩ q13
   let q17 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 5000 Cash.Proof.eps)
   let q19 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2500 Cash.Proof.eps)
   let q21 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1250 Cash.Proof.eps)
   let q23 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 625 Cash.Proof.eps)
   let q25 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 624 Cash.Proof.eps)
   let q27 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 312 Cash.Proof.eps)
   let q29 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 156 Cash.Proof.eps)
   let q31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 78 Cash.Proof.eps)
   let q33 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 39 Cash.Proof.eps)
   let q35 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 38 Cash.Proof.eps)
   let q37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 19 Cash.Proof.eps)
   let q39 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 18 Cash.Proof.eps)
   let q41 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 9 Cash.Proof.eps)
   let q43 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 8 Cash.Proof.eps)
   let q45 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 4 Cash.Proof.eps)
   let q47 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 2 Cash.Proof.eps)
   let q49 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q7 1 Cash.Proof.eps)
   let q50 := q3.eps
   let q51 := Cash.Proof.pre q50 1 Cash.Proof.eps
   have q52 := Cash.Proof.preL q7 _ _ _ 1 (@Cash.Proof.epsL ℝ q6 q51)
   have q53 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preR q4 _ _ _ 20 q52) (@Eq.refl Bool true)
   let q55 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 20 q51)
   have q56 := And.right (And.right (And.right (And.right (Dial.geo q2))))
   have q57 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q50 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q50) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.right (And.right q56))
   let q59 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 20 Cash.Proof.eps)
   let q61 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 10 Cash.Proof.eps)
   let q63 := Cash.Proof.pre q4 5 Cash.Proof.eps
   let q64 := Cash.Proof.leaf ⟨1, 0, 0⟩ q63
   let q66 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 4 Cash.Proof.eps)
   let q68 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 2 Cash.Proof.eps)
   have q69 := Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (@Cash.Proof.normSub ℝ _ q4 _ _ _ _ (@Cash.Proof.normAtom ℝ _ q4) (@Cash.Proof.normNeg ℝ _ _ _ _ (@Cash.Proof.normZero ℝ _) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.azr ℝ _ _))
     (And.left (And.right (Dial.geo q2)))
   have q70 := Cash.Proof.preB q4 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q71 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q70 rfl
   have q73 := fun (q67 : Cash.L.D q68 6) => Cash.L.Product.conflict _ _ _ q71 1 1 _ (Cash.L.packD _ _ q69) (Cash.L.packD _ _ q69) q67 (@Eq.refl Bool true)
   have q74 := Cash.Proof.preB q4 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q75 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q74 rfl
   have q77 := fun (q65 : Cash.L.D q66 6) => Cash.L.Product.conflict _ _ _ q75 _ _ _ (Cash.L.refute _ _ q73) (Cash.L.refute _ _ q73) q65 (@Eq.refl Bool true)
   have q78 := Cash.Proof.preB q4 _ _ _ 4 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q79 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q78 rfl
   have q81 := fun (q62 : Cash.L.D q64 6) => Cash.L.Product.conflict _ _ _ q79 _ 1 _ (Cash.L.refute _ _ q77) (Cash.L.packD _ _ q69) q62 (@Eq.refl Bool true)
   have q82 := Cash.Proof.preB q4 _ _ _ 5 5 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q83 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q82 rfl
   have q85 := fun (q60 : Cash.L.D q61 6) => Cash.L.Product.conflict _ _ _ q83 _ _ _ (Cash.L.refute _ _ q81) (Cash.L.refute _ _ q81) q60 (@Eq.refl Bool true)
   have q86 := Cash.Proof.preB q4 _ _ _ 10 10 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q87 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q86 rfl
   have q89 := fun (q58 : Cash.L.D q59 6) => Cash.L.Product.conflict _ _ _ q87 _ _ _ (Cash.L.refute _ _ q85) (Cash.L.refute _ _ q85) q58 (@Eq.refl Bool true)
   have q90 := Cash.Proof.preR q4 _ _ _ 20 (@Cash.Proof.epsR ℝ q6 q51)
   have q91 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q90 rfl
   have q93 := fun (q54 : Cash.L.D q55 6) => Cash.L.Product.conflict _ _ _ q91 1 _ _ (Cash.L.packD _ _ q57) (Cash.L.refute _ _ q89) q54 (@Eq.refl Bool true)
   let q95 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q4 20 (Cash.Proof.pre q7 1 q51))
   have q96 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.powDouble ℝ _ q4 1 _ q68 (@Cash.Proof.normPowOne ℝ _ q4 _ (@Cash.Proof.normAtom ℝ _ q4)) q71) q75
   have q97 := Cash.Proof.powSucc _ _ _ _ _ q96 (@Cash.Proof.normAtom ℝ q6 q4) q79
   have q98 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q97 q83) q87
   have q99 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q50) q98 q91
   have q100 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q7) q99 q53
   have q101 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q102 := @Cash.Proof.normNeg ℝ _ (q4 ^ 5) q64 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q97 q101
   have q103 := @Cash.Proof.aj ℝ q6 q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63)
   have q105 := @Cash.Proof.cLeaf ℝ q6 q63 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q106 := @Cash.Proof.left1 ℝ _ q95 (Cash.Proof.leaf ⟨0, 1, 0⟩ q63) q64 Cash.Proof.z q95 q105 (@Cash.Proof.azr ℝ q6 q95)
   let q107 := Cash.Proof.pre (Cash.L.Lg q64) 1 Cash.Proof.eps
   have q108 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q109 := Cash.Proof.pre (Cash.L.Lg q95) 1 Cash.Proof.eps
   let q110 := Cash.Proof.leaf ⟨1, 0, 0⟩ q109
   have q111 := Cash.Proof.left1 _ _ _ _ _ q108 (@Cash.Proof.azr ℝ q6 q110)
   let q112 := Cash.Proof.leaf ⟨0, 1, 0⟩ q107
   let q113 := Cash.Proof.node q110 q112
   have q152 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q7)
   have q153 := Cash.Proof.preB q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q153 rfl
   have q155 := Cash.Proof.preB q7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q156 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q155 rfl
   have q157 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q152 q154) q156
   have q158 := Cash.Proof.preB q7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q158 rfl
   have q160 := Cash.Proof.preB q7 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q161 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q160 rfl
   have q162 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q157 q159) (@Cash.Proof.normAtom ℝ q6 q7) q161
   have q163 := Cash.Proof.preB q7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q164 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q163 rfl
   have q165 := Cash.Proof.preB q7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q166 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q165 rfl
   have q167 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q162 q164) (@Cash.Proof.normAtom ℝ q6 q7) q166
   have q168 := Cash.Proof.preB q7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q169 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q168 rfl
   have q170 := Cash.Proof.preB q7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q170 rfl
   have q172 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q167 q169) (@Cash.Proof.normAtom ℝ q6 q7) q171
   have q173 := Cash.Proof.preB q7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q174 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q173 rfl
   have q175 := Cash.Proof.preB q7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q176 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 rfl
   have q177 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q172 q174) q176
   have q178 := Cash.Proof.preB q7 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q179 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q178 rfl
   have q180 := Cash.Proof.preB q7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q181 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q180 rfl
   have q182 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q177 q179) q181
   have q183 := Cash.Proof.preB q7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q184 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q183 rfl
   have q185 := Cash.Proof.powSucc _ _ _ _ _ q182 (@Cash.Proof.normAtom ℝ q6 q7) q184
   have q186 := Cash.Proof.preB q7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q186 rfl
   have q188 := Cash.Proof.preB q7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q188 rfl
   have q190 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q185 q187) q189
   have q191 := Cash.Proof.preB q7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q191 rfl
   have q193 := Cash.Proof.preB q7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q194 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q193 rfl
   have q195 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q190 q192) q194
   have q196 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q197 := @Cash.Proof.normNeg ℝ _ (q7 ^ 10000) q9 (Cash.Proof.leaf ⟨0, 1, 0⟩ q8) q195 q196
   have q198 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) q197 (@Cash.Proof.ajs ℝ _ _ _)
   have q199 := And.right (And.right (And.right (And.right (Dial.pay q2))))
   have q200 := And.left (And.right (And.right (And.right q199)))
   have q201 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q198 q200
   have q202 := @Cash.Proof.cLeaf ℝ q6 q8 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q203 := Cash.Proof.pre q12 1 Cash.Proof.eps
   have q204 := @Cash.Proof.cLeaf ℝ q6 q203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q205 := Cash.Proof.both _ _ _ _ _ _ _ q202 q204 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q208 := @Cash.Proof.cLeaf ℝ q6 q10 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q209 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q210 := Cash.Proof.both _ _ _ _ _ _ _ q208 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q211 := Cash.Proof.leaf ⟨1, 0, 0⟩ q13
   have q213 := @Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 69314718⟩) rfl
   have q214 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)
   have q215 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q216 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨69314719, 0, 99999999⟩ Cash.Proof.eps)
   have q217 := Cash.L.log2Upper _ _ q214 (Cash.Proof.left1 _ _ _ _ _ q215 q216)
   have q218 := Cash.Proof.mLeaf _ _ _ (⟨69314719, 0, 99999999⟩) (⟨100000000, 0, 69314718⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q219 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 69314718⟩) (⟨0, 100000000, 69314718⟩) q219 rfl
   have q221 := Cash.Proof.mulL _ _ _ _ _ _ q218 q220 (@Cash.Proof.aj ℝ _ _ _)
   have q222 := Cash.L.posScaleD _ _ _ 1 q213 q221 (Cash.L.packD _ _ q217)
   have q223 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 100000000, 69314718⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q222
   have q224 := @Cash.Proof.hpos ℝ q6 (⟨42750533624899993343776673363961, 0, 4464249⟩) rfl
   have q225 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨42750533624899993343776673363961, 0, 4464249⟩) (⟨42750533624899993343776673363961, 0, 4464249⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q226 := Cash.Proof.mLeaf _ _ _ (⟨0, 100000000, 69314718⟩) (⟨42750533624899993343776673363961, 0, 4464249⟩) (⟨0, 246703928064109981279887600000, 17856⟩) q219 rfl
   have q227 := Cash.Proof.mulL _ _ _ _ _ _ q225 q226 (@Cash.Proof.aj ℝ _ _ _)
   let q228 := Cash.Proof.pre (Cash.L.Lg q19) 1 Cash.Proof.eps
   have q229 := @Cash.Proof.aLeaf ℝ q6 q228 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q230 := @Cash.Proof.cLeaf ℝ q6 q228 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q231 := Cash.Proof.pre (Cash.L.Lg q17) 1 Cash.Proof.eps
   let q232 := Cash.Proof.leaf ⟨1, 0, 0⟩ q231
   have q233 := Cash.Proof.left1 _ _ _ _ _ q230 (@Cash.Proof.azr ℝ q6 q232)
   have q234 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) q192 q229 q233
   have q235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q231) (@Eq.refl Bool true)
   have q236 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) (⟨0, 4, 0⟩) (@Cash.Proof.epsR ℝ q6 q228) (@Eq.refl Bool true)
   let q237 := Cash.Proof.leaf ⟨2, 0, 0⟩ q231
   let q238 := Cash.Proof.leaf ⟨0, 4, 0⟩ q228
   have q239 := Cash.Proof.mulL _ _ _ _ _ _ q235 q236 (@Cash.Proof.aj ℝ q6 q237 q238)
   have q240 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q234)) q239
   have q241 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ q223 q224 q227) q240 (@Cash.Proof.both ℝ _ _ _ q237 q238 _ _ _ (@Cash.Proof.aj ℝ _ _ q237) (@Cash.Proof.aj ℝ _ _ q238) (@Cash.Proof.aj ℝ _ _ _))
   let q243 : ℝ := Nat.cast q3.d
   let q244 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 781 Cash.Proof.eps)
   let q245 := Cash.Proof.pre (Cash.L.Lg q244) 1 Cash.Proof.eps
   let q246 := Cash.Proof.leaf ⟨1, 0, 0⟩ q245
   let q247 := Cash.Proof.pre q243 1 Cash.Proof.eps
   let q248 := Cash.Proof.leaf ⟨1, 0, 0⟩ q247
   let q249 := Cash.Proof.pre (Cash.L.Lg q248) 1 Cash.Proof.eps
   let q250 := Cash.Proof.leaf ⟨0, 1, 0⟩ q249
   let q251 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 780 Cash.Proof.eps)
   let q252 := Cash.Proof.pre (Cash.L.Lg q251) 1 Cash.Proof.eps
   let q253 := Cash.Proof.node q246 (Cash.Proof.node q250 (Cash.Proof.leaf ⟨0, 1, 0⟩ q252))
   have q254 := Cash.Proof.preB q243 _ _ _ 780 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q254 rfl
   let q256 := Cash.Proof.leaf ⟨1, 0, 0⟩ q252
   let q257 := Cash.Proof.leaf ⟨1, 0, 0⟩ q249
   have q258 := @Cash.Proof.cLeaf ℝ q6 q249 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q259 := @Cash.Proof.cLeaf ℝ q6 q252 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q260 := Cash.Proof.both _ _ _ _ _ _ _ q258 q259 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q261 := Cash.Proof.left1 _ _ _ _ _ q260 (@Cash.Proof.azr ℝ q6 q246)
   have q262 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q251) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q244) q255
     (@Cash.Proof.ajs ℝ q6 q256 q257) q261
   let q266 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 390 Cash.Proof.eps)
   let q268 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 195 Cash.Proof.eps)
   let q270 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 194 Cash.Proof.eps)
   let q272 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 97 Cash.Proof.eps)
   let q274 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 96 Cash.Proof.eps)
   let q276 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 48 Cash.Proof.eps)
   let q278 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 24 Cash.Proof.eps)
   let q280 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 12 Cash.Proof.eps)
   let q282 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 6 Cash.Proof.eps)
   let q284 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 3 Cash.Proof.eps)
   let q286 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 2 Cash.Proof.eps)
   have q288 := Cash.Proof.mLeaf _ _ _ (⟨8, 0, 0⟩) (⟨8, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q289 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨3, 0, 0⟩) (⟨3, 0, 0⟩) (⟨6, 0, 0⟩) rfl
   have q290 := Cash.Proof.mLeaf _ _ _ (⟨4, 0, 0⟩) (⟨2, 0, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q291 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨3, 0, 0⟩) rfl
   have q292 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨2, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q293 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q294 := Cash.L.assemble _ _ _ _ _ _ q214 q214 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q292 q293
   have q295 := Cash.L.assemble _ _ _ _ _ _ q294 q214 (@Cash.Proof.hpos ℝ q6 (⟨4, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) q290 q291
   have q296 := Cash.L.assemble _ _ _ _ _ _ q295 q295 (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨8, 0, 0⟩) rfl) q288 q289
   have q297 := @Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)
   have q298 := Cash.Proof.mLeaf _ _ _ (⟨64, 0, 0⟩) (⟨15625, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q299 := Cash.L.assemble _ _ _ _ _ _ q296 q297 (@Cash.Proof.hpos ℝ q6 (⟨64, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q298 (@Cash.Proof.ajs ℝ _ _ _)
   have q300 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 1000000, 0⟩) (⟨1000000, 0, 0⟩) rfl
   have q301 := Cash.Proof.left0 _ _ _ _ _ q300 (@Cash.Proof.azl ℝ q6 q248)
   have q302 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1000000, 0, 0⟩) (⟨1000000, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q303 := Cash.L.packD _ _ (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 0⟩) rfl)
   have q304 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q302 q303
   have q305 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) rfl
   have q306 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normNat ℝ q6 1000000) q305
   have q307 := @Cash.Proof.ajs ℝ q6 q248 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps)
   have q308 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q243) q306 q307
   have q309 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q308 (And.left (Dial.geo q2))
   have q310 := @Cash.Proof.cLeaf ℝ q6 q247 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q311 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248 (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 0⟩ q247) Cash.Proof.z Cash.Proof.z Cash.Proof.z q300 q310
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q312 := Cash.Proof.mLeaf _ _ _ (⟨1000000, 0, 0⟩) (⟨1, 0, 999999⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q313 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 999999⟩) (⟨0, 1, 999999⟩) (@Cash.Proof.epsR ℝ q6 q247) (@Eq.refl Bool true)
   have q314 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q247)
   have q315 := Cash.L.posScaleD _ _ _ 6 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 999999⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q312 q313 q314) (Cash.L.negD _ _ 5 q311 (Cash.L.packD _ _ q309))
   have q316 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := @Cash.Proof.cLeaf ℝ q6 q247 (⟨0, 1, 999999⟩) (⟨1, 0, 999999⟩) rfl
   have q318 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨1, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1, 999999⟩ q247) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf
     ⟨1, 0, 999999⟩ q247) Cash.Proof.z Cash.Proof.z Cash.Proof.z q316 q317 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q319 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1000000, 0, 0⟩) (⟨0, 1000000, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q320 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 999999⟩) (⟨1000000, 0, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q247) rfl
   have q321 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248
   have q322 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 999999⟩ q247) (Cash.Proof.leaf ⟨1000000, 0, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248 (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1000000, 0⟩ Cash.Proof.eps) q248) q319 q320 q321
   have q323 := Cash.L.posScaleD _ _ _ 5 (@Cash.Proof.hpos ℝ q6 (⟨1000000, 0, 0⟩) rfl) q322 (Cash.L.negD _ _ _ q318 q315)
   have q324 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q325 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q326 := Cash.Proof.left1 _ _ _ _ _ q325 (@Cash.Proof.azr ℝ q6 q257)
   have q327 := Cash.Proof.both _ _ _ _ _ _ _ q326 q324 (@Cash.Proof.azr ℝ q6 q257)
   let q328 := Cash.Proof.node (Cash.Proof.node q257 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 6, 0⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q330 := fun (q287 : Cash.L.D q248 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) q299 q301 q327 _ _ _ _ q287 q304 q323 (@Cash.L.topD ℝ q6 q328) (@Eq.refl Bool true)
   have q331 := Cash.Proof.preB q243 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q332 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q331 rfl
   have q334 := fun (q285 : Cash.L.D q286 6) => Cash.L.Product.conflict _ _ _ q332 _ _ _ (Cash.L.refute _ _ q330) (Cash.L.refute _ _ q330) q285 (@Eq.refl Bool true)
   have q335 := Cash.Proof.preB q243 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q336 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q335 rfl
   have q338 := fun (q283 : Cash.L.D q284 6) => Cash.L.Product.conflict _ _ _ q336 _ _ _ (Cash.L.refute _ _ q334) (Cash.L.refute _ _ q330) q283 (@Eq.refl Bool true)
   have q339 := Cash.Proof.preB q243 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q339 rfl
   have q342 := fun (q281 : Cash.L.D q282 6) => Cash.L.Product.conflict _ _ _ q340 _ _ _ (Cash.L.refute _ _ q338) (Cash.L.refute _ _ q338) q281 (@Eq.refl Bool true)
   have q343 := Cash.Proof.preB q243 _ _ _ 6 6 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q344 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q343 rfl
   have q346 := fun (q279 : Cash.L.D q280 6) => Cash.L.Product.conflict _ _ _ q344 _ _ _ (Cash.L.refute _ _ q342) (Cash.L.refute _ _ q342) q279 (@Eq.refl Bool true)
   have q347 := Cash.Proof.preB q243 _ _ _ 12 12 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q348 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q347 rfl
   have q350 := fun (q277 : Cash.L.D q278 6) => Cash.L.Product.conflict _ _ _ q348 _ _ _ (Cash.L.refute _ _ q346) (Cash.L.refute _ _ q346) q277 (@Eq.refl Bool true)
   have q351 := Cash.Proof.preB q243 _ _ _ 24 24 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q352 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q351 rfl
   have q354 := fun (q275 : Cash.L.D q276 6) => Cash.L.Product.conflict _ _ _ q352 _ _ _ (Cash.L.refute _ _ q350) (Cash.L.refute _ _ q350) q275 (@Eq.refl Bool true)
   have q355 := Cash.Proof.preB q243 _ _ _ 48 48 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q356 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q355 rfl
   have q358 := fun (q273 : Cash.L.D q274 6) => Cash.L.Product.conflict _ _ _ q356 _ _ _ (Cash.L.refute _ _ q354) (Cash.L.refute _ _ q354) q273 (@Eq.refl Bool true)
   have q359 := Cash.Proof.preB q243 _ _ _ 96 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q360 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q359 rfl
   have q362 := fun (q271 : Cash.L.D q272 6) => Cash.L.Product.conflict _ _ _ q360 _ _ _ (Cash.L.refute _ _ q358) (Cash.L.refute _ _ q330) q271 (@Eq.refl Bool true)
   have q363 := Cash.Proof.preB q243 _ _ _ 97 97 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q364 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q363 rfl
   have q366 := fun (q269 : Cash.L.D q270 6) => Cash.L.Product.conflict _ _ _ q364 _ _ _ (Cash.L.refute _ _ q362) (Cash.L.refute _ _ q362) q269 (@Eq.refl Bool true)
   have q367 := Cash.Proof.preB q243 _ _ _ 194 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q368 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q367 rfl
   have q370 := fun (q267 : Cash.L.D q268 6) => Cash.L.Product.conflict _ _ _ q368 _ _ _ (Cash.L.refute _ _ q366) (Cash.L.refute _ _ q330) q267 (@Eq.refl Bool true)
   have q371 := Cash.Proof.preB q243 _ _ _ 195 195 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q372 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q371 rfl
   have q374 := fun (q265 : Cash.L.D q266 6) => Cash.L.Product.conflict _ _ _ q372 _ _ _ (Cash.L.refute _ _ q370) (Cash.L.refute _ _ q370) q265 (@Eq.refl Bool true)
   have q375 := Cash.Proof.preB q243 _ _ _ 390 390 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q376 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q375 rfl
   have q378 := fun (q264 : Cash.L.D q251 6) => Cash.L.Product.conflict _ _ _ q376 _ _ _ (Cash.L.refute _ _ q374) (Cash.L.refute _ _ q374) q264 (@Eq.refl Bool true)
   have q380 := fun (q263 : Cash.L.D q244 6) => Cash.L.Product.conflict _ _ _ q255 _ _ _ (Cash.L.refute _ _ q378) (Cash.L.refute _ _ q330) q263 rfl
   have q381 := @Cash.L.weaken ℝ _ q244 1 3 rfl (Cash.L.refute _ _ q380)
   have q382 := fun (q242 : Cash.L.D q253 3) => Cash.L.orClash _ _ _ _ q262 q381 q242
   have q383 := @Cash.L.unpackD ℝ q6 q253 Cash.Proof.Kind.eq (Cash.L.refute _ _ q382)
   have q384 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800019199872, 0, 0⟩) (⟨12800019199872, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) (@Eq.refl Bool true)
   have q385 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800019199872, 0, 0⟩) (⟨0, 12800019199872, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q386 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800019199872, 0, 0⟩) (⟨0, 12800019199872, 0⟩) (@Cash.Proof.epsR ℝ q6 q252) rfl
   have q387 := Cash.Proof.mulL _ _ _ _ _ _ q385 q386 (@Cash.Proof.aj ℝ _ _ _)
   let q388 := Cash.Proof.leaf ⟨12800019199872, 0, 0⟩ q245
   let q389 := Cash.Proof.leaf ⟨0, 12800019199872, 0⟩ q249
   let q390 := Cash.Proof.leaf ⟨0, 12800019199872, 0⟩ q252
   let q391 := Cash.Proof.node q389 q390
   have q392 := Cash.Proof.mulL _ _ _ _ _ _ q384 q387 (@Cash.Proof.aj ℝ q6 q388 q391)
   have q393 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q241 (Cash.Proof.heqMul _ _ _ q383 q392) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q388 q391 _ _ _ (@Cash.Proof.aj ℝ _ _ q388) (@Cash.Proof.aj ℝ _ _ q391))
     (@Cash.Proof.aj ℝ _ _ _))
   let q394 := q3.M
   let q395 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 1250 Cash.Proof.eps)
   let q396 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 2500 Cash.Proof.eps)
   have q397 := Cash.Proof.preB q394 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q398 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q397 rfl
   let q399 := Cash.Proof.pre (Cash.L.Lg q395) 1 Cash.Proof.eps
   have q400 := @Cash.Proof.aLeaf ℝ q6 q399 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q401 := @Cash.Proof.cLeaf ℝ q6 q399 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q402 := Cash.Proof.pre (Cash.L.Lg q396) 1 Cash.Proof.eps
   let q403 := Cash.Proof.leaf ⟨1, 0, 0⟩ q402
   have q404 := Cash.Proof.left1 _ _ _ _ _ q401 (@Cash.Proof.azr ℝ q6 q403)
   have q405 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q395) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q396) q398 q400 q404
   have q406 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q402) (@Eq.refl Bool true)
   have q407 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40000, 0, 0⟩) (⟨0, 80000, 0⟩) (@Cash.Proof.epsR ℝ q6 q399) (@Eq.refl Bool true)
   let q408 := Cash.Proof.leaf ⟨40000, 0, 0⟩ q402
   let q409 := Cash.Proof.leaf ⟨0, 80000, 0⟩ q399
   have q410 := Cash.Proof.mulL _ _ _ _ _ _ q406 q407 (@Cash.Proof.aj ℝ q6 q408 q409)
   have q411 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q405)) q410
   let q412 := Cash.Proof.pre (Cash.L.Lg q31) 1 Cash.Proof.eps
   have q413 := @Cash.Proof.aLeaf ℝ q6 q412 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q414 := @Cash.Proof.cLeaf ℝ q6 q412 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q415 := Cash.Proof.pre (Cash.L.Lg q29) 1 Cash.Proof.eps
   let q416 := Cash.Proof.leaf ⟨1, 0, 0⟩ q415
   have q417 := Cash.Proof.left1 _ _ _ _ _ q414 (@Cash.Proof.azr ℝ q6 q416)
   have q418 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) q176 q413 q417
   have q419 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨64, 0, 0⟩) (⟨64, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) (@Eq.refl Bool true)
   have q420 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨64, 0, 0⟩) (⟨0, 128, 0⟩) (@Cash.Proof.epsR ℝ q6 q412) (@Eq.refl Bool true)
   let q421 := Cash.Proof.leaf ⟨64, 0, 0⟩ q415
   let q422 := Cash.Proof.leaf ⟨0, 128, 0⟩ q412
   have q423 := Cash.Proof.mulL _ _ _ _ _ _ q419 q420 (@Cash.Proof.aj ℝ q6 q421 q422)
   have q424 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q418)) q423
   have q425 := Cash.Proof.hadd _ _ _ _ _ q411 q424 (@Cash.Proof.both ℝ _ q408 q409 q421 q422 _ _ _ (@Cash.Proof.aj ℝ _ q408 q421) (@Cash.Proof.ajs ℝ _ q409 q422) (@Cash.Proof.aj ℝ _ _ _))
   let q426 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨42750533624899993343776673363961, 0, 4464249⟩ Cash.Proof.eps) q237) q388
   let q427 := Cash.Proof.node q408 q421
   let q428 := Cash.Proof.node q426 q427
   let q429 := Cash.Proof.node q422 q409
   have q430 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q426 q427) (@Cash.Proof.aj ℝ q6 q428 q429)
   let q431 := Cash.Proof.node q428 q429
   have q432 := Cash.Proof.left0 _ _ _ _ _ q430 (@Cash.Proof.aj ℝ q6 q431 q391)
   let q433 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 246703928064109981279887600000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q238
   have q434 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q431 q391) q433
   have q435 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q393 q425 (Cash.Proof.left0 _ _ _ _ _ q432 q434)
   let q436 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 500 Cash.Proof.eps)
   let q437 := Cash.Proof.pre q12 1000 Cash.Proof.eps
   let q438 := Cash.Proof.leaf ⟨1, 0, 0⟩ q437
   have q439 := Cash.Proof.preB q12 _ _ _ 500 500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q439 rfl
   let q441 := Cash.Proof.pre (Cash.L.Lg q436) 1 Cash.Proof.eps
   have q442 := @Cash.Proof.aLeaf ℝ q6 q441 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q443 := @Cash.Proof.cLeaf ℝ q6 q441 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q444 := Cash.Proof.pre (Cash.L.Lg q438) 1 Cash.Proof.eps
   let q445 := Cash.Proof.leaf ⟨1, 0, 0⟩ q444
   have q446 := Cash.Proof.left1 _ _ _ _ _ q443 (@Cash.Proof.azr ℝ q6 q445)
   have q447 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q436) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q438) q440 q442 q446
   have q448 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q444) rfl
   have q449 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q441) (@Eq.refl Bool true)
   let q450 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q444
   let q451 := Cash.Proof.leaf ⟨0, 200000000, 0⟩ q441
   have q452 := Cash.Proof.mulL _ _ _ _ _ _ q448 q449 (@Cash.Proof.aj ℝ q6 q450 q451)
   have q453 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q447)) q452
   let q454 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 39 Cash.Proof.eps)
   let q455 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 78 Cash.Proof.eps)
   have q456 := Cash.Proof.preB q394 _ _ _ 39 39 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q457 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q456 rfl
   let q458 := Cash.Proof.pre (Cash.L.Lg q454) 1 Cash.Proof.eps
   have q459 := @Cash.Proof.aLeaf ℝ q6 q458 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q460 := @Cash.Proof.cLeaf ℝ q6 q458 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q461 := Cash.Proof.pre (Cash.L.Lg q455) 1 Cash.Proof.eps
   let q462 := Cash.Proof.leaf ⟨1, 0, 0⟩ q461
   have q463 := Cash.Proof.left1 _ _ _ _ _ q460 (@Cash.Proof.azr ℝ q6 q462)
   have q464 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q454) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q455) q457 q459 q463
   have q465 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1280000, 0, 0⟩) (⟨1280000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q461) (@Eq.refl Bool true)
   have q466 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨1280000, 0, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q458) (@Eq.refl Bool true)
   let q467 := Cash.Proof.leaf ⟨1280000, 0, 0⟩ q461
   let q468 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q458
   have q469 := Cash.Proof.mulL _ _ _ _ _ _ q465 q466 (@Cash.Proof.aj ℝ q6 q467 q468)
   have q470 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q464)) q469
   have q471 := Cash.Proof.hadd _ _ _ _ _ q453 q470 (@Cash.Proof.both ℝ _ q450 q451 q467 q468 _ _ _ (@Cash.Proof.aj ℝ _ q450 q467) (@Cash.Proof.aj ℝ _ q451 q468) (@Cash.Proof.aj ℝ _ _ _))
   let q472 := Cash.Proof.node q450 q467
   let q473 := Cash.Proof.node q428 q472
   have q474 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q428 q472) (@Cash.Proof.aj ℝ q6 q473 q429)
   let q475 := Cash.Proof.node q473 q429
   have q476 := Cash.Proof.left0 _ _ _ _ _ q474 (@Cash.Proof.aj ℝ q6 q475 q391)
   let q477 := Cash.Proof.node q451 q468
   let q478 := Cash.Proof.node q477 q433
   have q479 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q475 q391) q478
   have q480 := Cash.Proof.both _ _ _ _ _ _ _ q476 (@Cash.Proof.ajs ℝ q6 q433 q477) q479
   have q481 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q435 q471 q480
   have q482 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q483 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) (@Cash.Proof.normAtom ℝ _ _)
   let q484 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 2 Cash.Proof.eps)
   have q485 := Cash.Proof.preB q12 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q486 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q485 rfl
   have q487 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q488 := Cash.Proof.pre (Cash.L.Lg q484) 1 Cash.Proof.eps
   let q489 := Cash.Proof.leaf ⟨1, 0, 0⟩ q488
   have q490 := Cash.Proof.left1 _ _ _ _ _ q487 (@Cash.Proof.azr ℝ q6 q489)
   have q491 := Cash.L.sqLinked _ _ _ _ _ _ q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q484) q486 q482 q490
   have q492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25600000000, 0, 0⟩) (⟨25600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q488) (@Eq.refl Bool true)
   have q493 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25600000000, 0, 0⟩) (⟨0, 51200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   let q494 := Cash.Proof.leaf ⟨25600000000, 0, 0⟩ q488
   let q495 := Cash.Proof.leaf ⟨0, 51200000000, 0⟩ q13
   have q496 := Cash.Proof.mulL _ _ _ _ _ _ q492 q493 (@Cash.Proof.aj ℝ q6 q494 q495)
   have q497 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q491)) q496
   let q498 := Cash.Proof.node q473 q494
   have q499 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q473 q494) (@Cash.Proof.aj ℝ q6 q498 q429)
   let q500 := Cash.Proof.node q498 q429
   let q501 := Cash.Proof.node q391 q495
   have q502 := Cash.Proof.both _ _ _ _ _ _ _ q499 (@Cash.Proof.aj ℝ q6 q391 q495) (@Cash.Proof.aj ℝ q6 q500 q501)
   have q503 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q500 q501) q478
   have q504 := Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q481 q497 (Cash.Proof.left0 _ _ _ _ _ q502 q503)
   have q505 := @Cash.Proof.aLeaf ℝ q6 q461 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   let q506 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 156 Cash.Proof.eps)
   have q507 := Cash.Proof.preB q394 _ _ _ 78 78 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q507 rfl
   have q509 := @Cash.Proof.cLeaf ℝ q6 q461 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q510 := Cash.Proof.pre (Cash.L.Lg q506) 1 Cash.Proof.eps
   let q511 := Cash.Proof.leaf ⟨1, 0, 0⟩ q510
   have q512 := Cash.Proof.left0 _ _ _ _ _ q509 (@Cash.Proof.azl ℝ q6 q511)
   have q513 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q455) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q506) q508 q505 q512
   have q514 := @Cash.Proof.cLeaf ℝ q6 q510 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q515 := Cash.Proof.both _ _ _ _ _ _ _ q509 q514 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q516 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q461) rfl
   have q517 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q510) rfl
   let q518 := Cash.Proof.leaf ⟨0, 1, 1⟩ q510
   have q519 := Cash.Proof.mulL _ _ _ _ _ _ q516 q517 (@Cash.Proof.aj ℝ q6 q462 q518)
   have q520 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q519 (Cash.L.negD _ _ 4 q515 (Cash.L.packD _ _ q513))
   have q521 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q462 q518) Cash.Proof.Kind.eq q520
   have q522 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1280000, 0⟩) (⟨0, 1280000, 0⟩) (@Cash.Proof.epsR ℝ q6 q461) rfl
   have q523 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1280000, 0⟩) (⟨640000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q510) rfl
   let q524 := Cash.Proof.leaf ⟨0, 1280000, 0⟩ q461
   let q525 := Cash.Proof.leaf ⟨640000, 0, 0⟩ q510
   have q526 := Cash.Proof.mulL _ _ _ _ _ _ q522 q523 (@Cash.Proof.aj ℝ q6 q524 q525)
   let q527 := Cash.Proof.pre (Cash.L.Lg q276) 1 Cash.Proof.eps
   have q528 := @Cash.Proof.aLeaf ℝ q6 q527 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q529 := @Cash.Proof.cLeaf ℝ q6 q527 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q530 := Cash.Proof.pre (Cash.L.Lg q274) 1 Cash.Proof.eps
   let q531 := Cash.Proof.leaf ⟨1, 0, 0⟩ q530
   have q532 := Cash.Proof.left1 _ _ _ _ _ q529 (@Cash.Proof.azr ℝ q6 q531)
   have q533 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q276) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q274) q356 q528 q532
   have q534 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨102400153598976, 0, 0⟩) (⟨102400153598976, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q530) (@Eq.refl Bool true)
   have q535 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨102400153598976, 0, 0⟩) (⟨0, 204800307197952, 0⟩) (@Cash.Proof.epsR ℝ q6 q527) (@Eq.refl Bool true)
   let q536 := Cash.Proof.leaf ⟨102400153598976, 0, 0⟩ q530
   let q537 := Cash.Proof.leaf ⟨0, 204800307197952, 0⟩ q527
   have q538 := Cash.Proof.mulL _ _ _ _ _ _ q534 q535 (@Cash.Proof.aj ℝ q6 q536 q537)
   have q539 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q533)) q538
   let q540 := Cash.Proof.pre (Real.log q4) 1 Cash.Proof.eps
   have q541 := @Cash.Proof.cLeaf ℝ q6 q540 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q542 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 (Real.log q4)) q541
   have q543 := @Cash.Proof.cLeaf ℝ q6 q13 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q544 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ _ _) q543
   have q545 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q540) q14
   have q546 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (Cash.Proof.normSub _ _ _ _ _ q542 q544 q545) (And.right (And.right (Cash.L.Rules.inv q4)))
   have q547 := @Cash.Proof.cLeaf ℝ q6 q540 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q548 := Cash.Proof.leaf ⟨1, 0, 0⟩ q540
   have q549 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q540) q14 q548 q211 Cash.Proof.z Cash.Proof.z Cash.Proof.z q547 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q550 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q548 q211) Cash.Proof.Kind.eq (Cash.L.negD _ _ 4 q549 (Cash.L.packD _ _ q546))
   have q551 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 150000, 0⟩) (⟨0, 150000, 0⟩) (@Cash.Proof.epsR ℝ q6 q540) (@Eq.refl Bool true)
   have q552 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 150000, 0⟩) (⟨0, 150000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   let q553 := Cash.Proof.leaf ⟨0, 150000, 0⟩ q540
   let q554 := Cash.Proof.leaf ⟨0, 150000, 0⟩ q13
   have q555 := Cash.Proof.mulL _ _ _ _ _ _ q551 q552 (@Cash.Proof.aj ℝ q6 q553 q554)
   have q556 := Cash.Proof.hadd _ _ _ _ _ q539 (Cash.Proof.heqMul _ _ _ q550 q555) (@Cash.Proof.left0 ℝ _ q536 q537 _ _ _ (@Cash.Proof.right0 ℝ _ q553 q554 q536 _ _ (@Cash.Proof.aj ℝ _ q536 q553) (@Cash.Proof.aj ℝ _ _ q554))
     (@Cash.Proof.aj ℝ _ _ q537))
   let q557 := Cash.Proof.node q536 q553
   let q558 := Cash.Proof.node q525 q557
   have q559 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q525 q557) (@Cash.Proof.aj ℝ q6 q524 q558)
   let q560 := Cash.Proof.node q524 q558
   have q561 := Cash.Proof.right0 _ _ _ _ _ q559 (@Cash.Proof.aj ℝ q6 q560 q554)
   have q562 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q560 q554) q537
   have q563 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q521 q526) q556 (Cash.Proof.right0 _ _ _ _ _ q561 q562)
   let q564 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 50000 Cash.Proof.eps)
   let q565 := Cash.Proof.pre q243 100000 Cash.Proof.eps
   let q566 := Cash.Proof.leaf ⟨1, 0, 0⟩ q565
   have q567 := Cash.Proof.preB q243 _ _ _ 50000 50000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q568 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q567 rfl
   let q569 := Cash.Proof.pre (Cash.L.Lg q564) 1 Cash.Proof.eps
   have q570 := @Cash.Proof.aLeaf ℝ q6 q569 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q571 := @Cash.Proof.cLeaf ℝ q6 q569 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q572 := Cash.Proof.pre (Cash.L.Lg q566) 1 Cash.Proof.eps
   let q573 := Cash.Proof.leaf ⟨1, 0, 0⟩ q572
   have q574 := Cash.Proof.left1 _ _ _ _ _ q571 (@Cash.Proof.azr ℝ q6 q573)
   have q575 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q564) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q566) q568 q570 q574
   have q576 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000149999, 0, 0⟩) (⟨100000149999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q572) rfl
   have q577 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨100000149999, 0, 0⟩) (⟨0, 200000299998, 0⟩) (@Cash.Proof.epsR ℝ q6 q569) (@Eq.refl Bool true)
   let q578 := Cash.Proof.leaf ⟨100000149999, 0, 0⟩ q572
   let q579 := Cash.Proof.leaf ⟨0, 200000299998, 0⟩ q569
   have q580 := Cash.Proof.mulL _ _ _ _ _ _ q576 q577 (@Cash.Proof.aj ℝ q6 q578 q579)
   have q581 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q575)) q580
   let q583 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 7 Cash.Proof.eps)
   let q584 := Cash.Proof.pre (Cash.L.Lg q583) 1 Cash.Proof.eps
   let q585 := Cash.Proof.leaf ⟨1, 0, 0⟩ q584
   let q586 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 6 Cash.Proof.eps)
   let q587 := Cash.Proof.pre (Cash.L.Lg q586) 1 Cash.Proof.eps
   let q588 := Cash.Proof.node (Cash.Proof.node q585 (Cash.Proof.leaf ⟨0, 1, 0⟩ q587)) q14
   have q589 := Cash.Proof.preB q12 _ _ _ 6 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q590 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q589 rfl
   let q591 := Cash.Proof.leaf ⟨1, 0, 0⟩ q587
   have q592 := @Cash.Proof.cLeaf ℝ q6 q587 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q593 := @Cash.Proof.left1 ℝ _ q585 (Cash.Proof.leaf ⟨0, 1, 0⟩ q587) q591 Cash.Proof.z q585 q592 (@Cash.Proof.azr ℝ q6 q585)
   have q594 := Cash.Proof.both _ _ _ _ _ _ _ q593 q209 (@Cash.Proof.azr ℝ q6 q585)
   have q595 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q586) q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q583) q590 (@Cash.Proof.aj ℝ q6 q591 q211) q594
   let q599 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 3 Cash.Proof.eps)
   let q602 := Cash.Proof.leaf ⟨1, 0, 0⟩ q203
   have q603 := And.right (And.right (@Cash.Rules.inv_rule ℝ q6 q4))
   have q605 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ q6) (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q606 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.invOther ℝ _ q4 q4 _ q602 (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 q12)) q605 (@Cash.Proof.azr ℝ q6 q602)
   let q611 := Cash.Proof.pre q4 1 Cash.Proof.eps
   have q612 := @Cash.Proof.cLeaf ℝ q6 q611 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q613 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) q612
   have q614 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨0, 1, 0⟩ q611)
   have q615 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normZero ℝ q6) q613 q614
   have q618 := fun (q610 : q4 ≤ 0) => have q616 := (Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q615 q610 :); have q617 := (Cash.L.intersect _ 5 2 (Cash.L.packD _ _ q616) (@Cash.L.negD ℝ _ _ _ 1 q612 (Cash.L.packD _ _ q69)) :);
     (Cash.L.botD _ q617 :)
   have q619 := fun (q601 : Cash.L.D q602 6) => have q609 := (fun (q604 : 0 < q4⁻¹) => have q607 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ q606 q604 :); have q608 := (Cash.L.intersect _ 1 _ (Cash.L.packD _ _ q607) q601 :);
     (Cash.L.botD _ q608 :) :); (Or.elim (And.left q603) q609 q618 :)
   have q621 := fun (q600 : Cash.L.D q484 6) => Cash.L.Product.conflict _ _ _ q486 _ _ _ (Cash.L.refute _ _ q619) (Cash.L.refute _ _ q619) q600 rfl
   have q622 := Cash.Proof.preB q12 _ _ _ 2 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q623 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q622 rfl
   have q625 := fun (q598 : Cash.L.D q599 6) => Cash.L.Product.conflict _ _ _ q623 _ _ _ (Cash.L.refute _ _ q621) (Cash.L.refute _ _ q619) q598 (@Eq.refl Bool true)
   have q626 := Cash.Proof.preB q12 _ _ _ 3 3 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q627 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q626 rfl
   have q629 := fun (q597 : Cash.L.D q586 6) => Cash.L.Product.conflict _ _ _ q627 _ _ _ (Cash.L.refute _ _ q625) (Cash.L.refute _ _ q625) q597 (@Eq.refl Bool true)
   have q631 := fun (q596 : Cash.L.D q583 6) => Cash.L.Product.conflict _ _ _ q590 _ _ _ (Cash.L.refute _ _ q629) (Cash.L.refute _ _ q619) q596 rfl
   have q632 := @Cash.L.weaken ℝ _ q583 1 3 rfl (Cash.L.refute _ _ q631)
   have q633 := fun (q582 : Cash.L.D q588 3) => Cash.L.orClash _ _ _ _ q595 q632 q582
   have q634 := @Cash.L.unpackD ℝ q6 q588 Cash.Proof.Kind.eq (Cash.L.refute _ _ q633)
   have q635 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q636 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q584) (@Eq.refl Bool true)
   have q637 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q587) (@Eq.refl Bool true)
   let q638 := Cash.Proof.leaf ⟨12800000000, 0, 0⟩ q584
   let q639 := Cash.Proof.leaf ⟨0, 12800000000, 0⟩ q587
   have q640 := Cash.Proof.mulL _ _ _ _ _ _ q636 q637 (@Cash.Proof.aj ℝ q6 q638 q639)
   let q641 := Cash.Proof.leaf ⟨0, 12800000000, 0⟩ q13
   have q642 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q638 q639) q641
   have q643 := Cash.Proof.heqMul _ _ _ q634 (Cash.Proof.mulL _ _ _ _ _ _ q640 q635 q642)
   let q644 := Cash.Proof.node q578 q638
   have q645 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q578 q638) (@Cash.Proof.aj ℝ q6 q644 q579)
   let q646 := Cash.Proof.node q644 q579
   have q647 := Cash.Proof.right0 _ _ _ _ _ q645 (@Cash.Proof.aj ℝ q6 q646 q639)
   have q648 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q646 q639) q641
   have q649 := Cash.Proof.hadd _ _ _ _ _ q581 q643 (Cash.Proof.right0 _ _ _ _ _ q647 q648)
   let q650 := Cash.Proof.pre q394 1 Cash.Proof.eps
   let q651 := Cash.Proof.leaf ⟨1, 0, 0⟩ q650
   let q652 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 2 Cash.Proof.eps)
   have q653 := Cash.Proof.preB q394 _ _ _ 1 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q654 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q653 rfl
   let q655 := Cash.Proof.pre (Cash.L.Lg q651) 1 Cash.Proof.eps
   have q656 := @Cash.Proof.aLeaf ℝ q6 q655 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q657 := @Cash.Proof.cLeaf ℝ q6 q655 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q658 := Cash.Proof.pre (Cash.L.Lg q652) 1 Cash.Proof.eps
   let q659 := Cash.Proof.leaf ⟨1, 0, 0⟩ q658
   have q660 := Cash.Proof.left1 _ _ _ _ _ q657 (@Cash.Proof.azr ℝ q6 q659)
   have q661 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q652) q654 q656 q660
   have q662 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40960000, 0, 0⟩) (⟨40960000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q658) (@Eq.refl Bool true)
   have q663 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨40960000, 0, 0⟩) (⟨0, 81920000, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   let q664 := Cash.Proof.leaf ⟨40960000, 0, 0⟩ q658
   let q665 := Cash.Proof.leaf ⟨0, 81920000, 0⟩ q655
   have q666 := Cash.Proof.mulL _ _ _ _ _ _ q662 q663 (@Cash.Proof.aj ℝ q6 q664 q665)
   have q667 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q661)) q666
   let q668 := Cash.Proof.node q644 q664
   have q669 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q644 q664) (@Cash.Proof.aj ℝ q6 q668 q579)
   let q670 := Cash.Proof.node q668 q579
   have q671 := Cash.Proof.left0 _ _ _ _ _ q669 (@Cash.Proof.aj ℝ q6 q670 q639)
   let q672 := Cash.Proof.node q670 q639
   have q673 := @Cash.Proof.aj ℝ q6 q672 (Cash.Proof.node q665 q641)
   have q674 := Cash.Proof.both _ _ _ _ _ _ _ q671 (@Cash.Proof.ajs ℝ q6 q641 q665) q673
   have q675 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q649 q667 q674
   have q676 := @Cash.Proof.aLeaf ℝ q6 q107 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q677 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q678 := Cash.Proof.pre (Cash.L.Lg q61) 1 Cash.Proof.eps
   have q679 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q678)
   have q680 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q64) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q61) q83 q676 (Cash.Proof.left0 _ _ _ _ _ q677 q679)
   have q681 := @Cash.Proof.cLeaf ℝ q6 q678 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q682 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q107) (Cash.Proof.leaf ⟨1, 0, 0⟩ q678) (Cash.Proof.leaf ⟨2, 0, 0⟩ q107) (Cash.Proof.leaf ⟨0, 1, 0⟩ q678) Cash.Proof.z Cash.Proof.z Cash.Proof.z q677 q681
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q683 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q107) rfl
   have q684 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q678) (@Eq.refl Bool true)
   let q685 := Cash.Proof.leaf ⟨1, 0, 0⟩ q107
   let q686 := Cash.Proof.leaf ⟨0, 1, 1⟩ q678
   have q687 := Cash.Proof.mulL _ _ _ _ _ _ q683 q684 (@Cash.Proof.aj ℝ q6 q685 q686)
   have q688 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q687 (Cash.L.negD _ _ 4 q682 (Cash.L.packD _ _ q680))
   have q689 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q685 q686) Cash.Proof.Kind.eq q688
   have q690 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨40000, 0, 0⟩) (⟨40000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q107) rfl
   have q691 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨40000, 0, 0⟩) (⟨0, 20000, 0⟩) (@Cash.Proof.epsR ℝ q6 q678) rfl
   let q692 := Cash.Proof.leaf ⟨40000, 0, 0⟩ q107
   let q693 := Cash.Proof.leaf ⟨0, 20000, 0⟩ q678
   have q694 := Cash.Proof.mulL _ _ _ _ _ _ q690 q691 (@Cash.Proof.aj ℝ q6 q692 q693)
   let q695 := Cash.Proof.node q692 q665
   have q696 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q665 q692) (@Cash.Proof.aj ℝ q6 q695 q641)
   let q697 := Cash.Proof.node q695 q641
   have q698 := Cash.Proof.left1 _ _ _ _ _ q696 (@Cash.Proof.aj ℝ q6 q672 q697)
   have q699 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q672 q697) q693
   have q700 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q675 (Cash.Proof.heqMul _ _ _ q689 q694) (Cash.Proof.right0 _ _ _ _ _ q698 q699)
   let q701 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 25000 Cash.Proof.eps)
   have q702 := Cash.Proof.preB q243 _ _ _ 25000 25000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q703 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q702 rfl
   let q704 := Cash.Proof.pre (Cash.L.Lg q701) 1 Cash.Proof.eps
   have q705 := @Cash.Proof.aLeaf ℝ q6 q704 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q706 := @Cash.Proof.cLeaf ℝ q6 q704 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q707 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q569)
   have q708 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q701) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q564) q703 q705 (Cash.Proof.left1 _ _ _ _ _ q706 q707)
   have q709 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200000299998, 0, 0⟩) (⟨200000299998, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q569) rfl
   have q710 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨200000299998, 0, 0⟩) (⟨0, 400000599996, 0⟩) (@Cash.Proof.epsR ℝ q6 q704) (@Eq.refl Bool true)
   let q711 := Cash.Proof.leaf ⟨0, 400000599996, 0⟩ q704
   have q712 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨200000299998, 0, 0⟩ q569) q711
   have q713 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q708)) (Cash.Proof.mulL _ _ _ _ _ _ q709 q710 q712)
   let q715 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 9 Cash.Proof.eps)
   let q716 := Cash.Proof.pre (Cash.L.Lg q715) 1 Cash.Proof.eps
   let q717 := Cash.Proof.leaf ⟨1, 0, 0⟩ q716
   let q718 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 8 Cash.Proof.eps)
   let q719 := Cash.Proof.pre (Cash.L.Lg q718) 1 Cash.Proof.eps
   let q720 := Cash.Proof.node q717 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q719) (Cash.Proof.leaf ⟨0, 1, 0⟩ q655))
   have q721 := Cash.Proof.preB q394 _ _ _ 8 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q722 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q721 rfl
   let q723 := Cash.Proof.leaf ⟨1, 0, 0⟩ q719
   let q724 := Cash.Proof.leaf ⟨1, 0, 0⟩ q655
   have q725 := @Cash.Proof.cLeaf ℝ q6 q719 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q726 := @Cash.Proof.cLeaf ℝ q6 q655 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q727 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q719) (Cash.Proof.leaf ⟨0, 1, 0⟩ q655) q723 q724 Cash.Proof.z Cash.Proof.z Cash.Proof.z q725 q726 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q728 := Cash.Proof.left1 _ _ _ _ _ q727 (@Cash.Proof.azr ℝ q6 q717)
   have q729 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q718) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q715) q722
     (@Cash.Proof.aj ℝ q6 q723 q724) q728
   let q733 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 4 Cash.Proof.eps)
   let q737 := Cash.Proof.pre q3.zmin 1 Cash.Proof.eps
   let q738 := Cash.Proof.leaf ⟨1, 0, 0⟩ q737
   let q742 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 250 Cash.Proof.eps)
   let q744 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 125 Cash.Proof.eps)
   let q746 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 124 Cash.Proof.eps)
   let q748 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 62 Cash.Proof.eps)
   let q750 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 31 Cash.Proof.eps)
   let q752 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 30 Cash.Proof.eps)
   let q754 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 15 Cash.Proof.eps)
   let q756 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q12 14 Cash.Proof.eps)
   have q757 := Cash.Proof.preB q12 _ _ _ 7 7 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q758 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q757 rfl
   have q760 := fun (q755 : Cash.L.D q756 6) => Cash.L.Product.conflict _ _ _ q758 _ _ _ (Cash.L.refute _ _ q631) (Cash.L.refute _ _ q631) q755 (@Eq.refl Bool true)
   have q761 := Cash.Proof.preB q12 _ _ _ 14 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q762 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q761 rfl
   have q764 := fun (q753 : Cash.L.D q754 6) => Cash.L.Product.conflict _ _ _ q762 _ _ _ (Cash.L.refute _ _ q760) (Cash.L.refute _ _ q619) q753 (@Eq.refl Bool true)
   have q765 := Cash.Proof.preB q12 _ _ _ 15 15 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q766 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q765 rfl
   have q768 := fun (q751 : Cash.L.D q752 6) => Cash.L.Product.conflict _ _ _ q766 _ _ _ (Cash.L.refute _ _ q764) (Cash.L.refute _ _ q764) q751 (@Eq.refl Bool true)
   have q769 := Cash.Proof.preB q12 _ _ _ 30 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q770 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q769 rfl
   have q772 := fun (q749 : Cash.L.D q750 6) => Cash.L.Product.conflict _ _ _ q770 _ _ _ (Cash.L.refute _ _ q768) (Cash.L.refute _ _ q619) q749 (@Eq.refl Bool true)
   have q773 := Cash.Proof.preB q12 _ _ _ 31 31 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q774 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q773 rfl
   have q776 := fun (q747 : Cash.L.D q748 6) => Cash.L.Product.conflict _ _ _ q774 _ _ _ (Cash.L.refute _ _ q772) (Cash.L.refute _ _ q772) q747 (@Eq.refl Bool true)
   have q777 := Cash.Proof.preB q12 _ _ _ 62 62 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q778 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q777 rfl
   have q780 := fun (q745 : Cash.L.D q746 6) => Cash.L.Product.conflict _ _ _ q778 _ _ _ (Cash.L.refute _ _ q776) (Cash.L.refute _ _ q776) q745 (@Eq.refl Bool true)
   have q781 := Cash.Proof.preB q12 _ _ _ 124 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q782 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q781 rfl
   have q784 := fun (q743 : Cash.L.D q744 6) => Cash.L.Product.conflict _ _ _ q782 _ _ _ (Cash.L.refute _ _ q780) (Cash.L.refute _ _ q619) q743 (@Eq.refl Bool true)
   have q785 := Cash.Proof.preB q12 _ _ _ 125 125 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q786 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q785 rfl
   have q788 := fun (q741 : Cash.L.D q742 6) => Cash.L.Product.conflict _ _ _ q786 _ _ _ (Cash.L.refute _ _ q784) (Cash.L.refute _ _ q784) q741 (@Eq.refl Bool true)
   have q789 := Cash.Proof.preB q12 _ _ _ 250 250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q790 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q789 rfl
   have q792 := fun (q740 : Cash.L.D q436 6) => Cash.L.Product.conflict _ _ _ q790 _ _ _ (Cash.L.refute _ _ q788) (Cash.L.refute _ _ q788) q740 (@Eq.refl Bool true)
   have q794 := fun (q739 : Cash.L.D q438 6) => Cash.L.Product.conflict _ _ _ q440 _ _ _ (Cash.L.refute _ _ q792) (Cash.L.refute _ _ q792) q739 rfl
   have q795 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q12)
   have q796 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q795 q486) (@Cash.Proof.normAtom ℝ q6 q12) q623
   have q797 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q796 q627) (@Cash.Proof.normAtom ℝ q6 q12) q590
   have q798 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q797 q758) (@Cash.Proof.normAtom ℝ q6 q12) q762
   have q799 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q798 q766) (@Cash.Proof.normAtom ℝ q6 q12) q770
   have q800 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q799 q774) q778
   have q801 := Cash.Proof.powSucc _ _ _ _ _ q800 (@Cash.Proof.normAtom ℝ q6 q12) q782
   have q802 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q801 q786) q790
   have q803 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q804 := @Cash.Proof.normNeg ℝ _ (q12 ^ 1000) q438 (Cash.Proof.leaf ⟨0, 1, 0⟩ q437) (Cash.Proof.powDouble _ _ _ _ q802 q440) q803
   have q805 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q3.zmin) q804 (@Cash.Proof.ajs ℝ _ q738 _)
   have q806 := And.left (And.right (And.right (And.right (Dial.geo q2))))
   have q807 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q805 q806
   have q808 := @Cash.Proof.cLeaf ℝ q6 q437 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q809 := @Cash.Proof.cLeaf ℝ q6 q737 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q810 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q437) q738 q438 (Cash.Proof.leaf ⟨0, 1, 0⟩ q737) Cash.Proof.z Cash.Proof.z Cash.Proof.z q808 q809 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q811 := @Cash.Proof.cLeaf ℝ q6 q737 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q812 := @Cash.Proof.both ℝ _ q438 (Cash.Proof.leaf ⟨0, 1, 0⟩ q737) (Cash.Proof.leaf ⟨0, 1, 0⟩ q437) q738 Cash.Proof.z Cash.Proof.z Cash.Proof.z q803 q811 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q813 := Cash.L.negD _ _ 6 q812 (Cash.L.negD _ _ 5 q810 (Cash.L.packD _ _ q807))
   have q814 := Cash.Proof.left0 _ _ _ _ _ q808 (@Cash.Proof.azl ℝ q6 q738)
   have q815 := @Cash.Proof.cLeaf ℝ q6 q444 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q816 := Cash.Proof.pre (Cash.L.Lg q738) 1 Cash.Proof.eps
   let q817 := Cash.Proof.leaf ⟨1, 0, 0⟩ q816
   have q818 := Cash.Proof.left0 _ _ _ _ _ q815 (@Cash.Proof.azl ℝ q6 q817)
   have q819 := @Cash.Proof.cLeaf ℝ q6 q444 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q820 := @Cash.Proof.cLeaf ℝ q6 q816 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q821 := Cash.Proof.both _ _ _ _ _ _ _ q819 q820 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   let q822 := Cash.Proof.leaf ⟨0, 1, 0⟩ q816
   let q823 := Cash.Proof.node q445 q822
   have q825 := fun (q736 : Cash.L.D q738 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q738) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q438) q814 q818 _ _ 5 7 q736 (Cash.L.refute _ _ q794) q813
     (Cash.L.negD _ _ _ q821 (@Cash.L.topD ℝ q6 q823)) (@Eq.refl Bool true)
   have q826 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ (@Cash.Proof.normSub ℝ _ q394 _ q651 _ _ (@Cash.Proof.normAtom ℝ _ q394) (@Cash.Proof.normNeg ℝ _ _ q738 _ (@Cash.Proof.normAtom ℝ q6 q3.zmin) q809) (@Cash.Proof.ajs ℝ _ q651 _))
     (And.left q56)
   have q827 := @Cash.Proof.cLeaf ℝ q6 q650 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q828 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q737) q651 q738 (Cash.Proof.leaf ⟨0, 1, 0⟩ q650) Cash.Proof.z Cash.Proof.z Cash.Proof.z q811 q827 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q829 := @Cash.Proof.cLeaf ℝ q6 q650 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q830 := @Cash.Proof.both ℝ _ q738 (Cash.Proof.leaf ⟨0, 1, 0⟩ q650) (Cash.Proof.leaf ⟨0, 1, 0⟩ q737) q651 Cash.Proof.z Cash.Proof.z Cash.Proof.z q809 q829 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q831 := Cash.L.negD _ _ 6 q830 (Cash.L.negD _ _ 5 q828 (Cash.L.packD _ _ q826))
   have q832 := Cash.Proof.left0 _ _ _ _ _ q811 (@Cash.Proof.azl ℝ q6 q651)
   have q833 := Cash.Proof.left1 _ _ _ _ _ q820 (@Cash.Proof.azr ℝ q6 q724)
   let q834 := Cash.Proof.node q724 q822
   have q836 := fun (q735 : Cash.L.D q651 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q738) q832 q833 _ _ 5 _ q735 (Cash.L.refute _ _ q825) q831
     (@Cash.L.topD ℝ q6 q834) (@Eq.refl Bool true)
   have q838 := fun (q734 : Cash.L.D q652 6) => Cash.L.Product.conflict _ _ _ q654 _ _ _ (Cash.L.refute _ _ q836) (Cash.L.refute _ _ q836) q734 rfl
   have q839 := Cash.Proof.preB q394 _ _ _ 2 2 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q840 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q839 rfl
   have q842 := fun (q732 : Cash.L.D q733 6) => Cash.L.Product.conflict _ _ _ q840 _ _ _ (Cash.L.refute _ _ q838) (Cash.L.refute _ _ q838) q732 (@Eq.refl Bool true)
   have q843 := Cash.Proof.preB q394 _ _ _ 4 4 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q844 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q843 rfl
   have q846 := fun (q731 : Cash.L.D q718 6) => Cash.L.Product.conflict _ _ _ q844 _ _ _ (Cash.L.refute _ _ q842) (Cash.L.refute _ _ q842) q731 (@Eq.refl Bool true)
   have q848 := fun (q730 : Cash.L.D q715 6) => Cash.L.Product.conflict _ _ _ q722 _ _ _ (Cash.L.refute _ _ q846) (Cash.L.refute _ _ q836) q730 rfl
   have q849 := @Cash.L.weaken ℝ _ q715 1 3 rfl (Cash.L.refute _ _ q848)
   have q850 := fun (q714 : Cash.L.D q720 3) => Cash.L.orClash _ _ _ _ q729 q849 q714
   have q851 := @Cash.L.unpackD ℝ q6 q720 Cash.Proof.Kind.eq (Cash.L.refute _ _ q850)
   have q852 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q716) (@Eq.refl Bool true)
   have q853 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q719) (@Eq.refl Bool true)
   have q854 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   let q855 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q719
   let q856 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q655
   have q857 := Cash.Proof.mulL _ _ _ _ _ _ q853 q854 (@Cash.Proof.aj ℝ q6 q855 q856)
   let q858 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q716
   have q859 := @Cash.Proof.aj ℝ q6 q858 (Cash.Proof.node q855 q856)
   have q860 := Cash.Proof.heqMul _ _ _ q851 (Cash.Proof.mulL _ _ _ _ _ _ q852 q857 q859)
   let q861 := Cash.Proof.pre (Cash.L.Lg q33) 1 Cash.Proof.eps
   have q862 := @Cash.Proof.aLeaf ℝ q6 q861 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q863 := @Cash.Proof.cLeaf ℝ q6 q861 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q864 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q412)
   have q865 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q31) q174 q862 (Cash.Proof.left1 _ _ _ _ _ q863 q864)
   have q866 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨128, 0, 0⟩) (⟨128, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q412) rfl
   have q867 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨128, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q861) (@Eq.refl Bool true)
   let q868 := Cash.Proof.leaf ⟨128, 0, 0⟩ q412
   let q869 := Cash.Proof.leaf ⟨0, 256, 0⟩ q861
   have q870 := Cash.Proof.mulL _ _ _ _ _ _ q866 q867 (@Cash.Proof.aj ℝ q6 q868 q869)
   have q871 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q865)) q870
   have q872 := Cash.Proof.hadd _ _ _ _ _ q860 q871 (@Cash.Proof.both ℝ _ q858 _ q868 q869 _ _ _ (@Cash.Proof.aj ℝ _ q858 q868) (@Cash.Proof.aj ℝ _ _ q869) (@Cash.Proof.aj ℝ _ _ _))
   have q873 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q713 q872 (@Cash.Proof.both ℝ _ _ q711 _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.right1 ℝ _ _ q869 q711 _ _ (@Cash.Proof.ajs ℝ _ q711 q869) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q874 := @Cash.Proof.cLeaf ℝ q6 q569 (⟨0, 200000299998, 0⟩) (⟨200000299998, 0, 0⟩) rfl
   let q875 := Cash.Proof.node q858 q868
   have q876 := Cash.Proof.right0 _ _ _ _ _ q874 (@Cash.Proof.azl ℝ q6 q875)
   have q877 := Cash.Proof.left1 _ _ _ _ _ q876 (@Cash.Proof.aj ℝ q6 q668 q875)
   let q878 := Cash.Proof.node q668 q875
   have q879 := Cash.Proof.left0 _ _ _ _ _ q877 (@Cash.Proof.aj ℝ q6 q878 q639)
   have q880 := @Cash.Proof.aLeaf ℝ q6 q655 (⟨0, 81920000, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 92160000, 0⟩) rfl
   let q881 := Cash.Proof.node q855 q692
   let q882 := Cash.Proof.leaf ⟨0, 92160000, 0⟩ q655
   have q883 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q692 q855) q880 (@Cash.Proof.aj ℝ q6 q881 q882)
   let q884 := Cash.Proof.node q711 q641
   have q885 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q641 q711) (@Cash.Proof.aj ℝ q6 q869 q884)
   let q886 := Cash.Proof.node q881 q882
   let q887 := Cash.Proof.node q869 q884
   have q888 := Cash.Proof.both _ _ _ _ _ _ _ q883 q885 (@Cash.Proof.aj ℝ q6 q886 q887)
   let q889 := Cash.Proof.node q878 q639
   let q890 := Cash.Proof.node q886 q887
   have q891 := Cash.Proof.both _ _ _ _ _ _ _ q879 q888 (@Cash.Proof.aj ℝ q6 q889 q890)
   have q892 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q889 q890) q693
   have q893 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q700 q873 (Cash.Proof.left0 _ _ _ _ _ q891 q892)
   have q894 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 150000, 0⟩) (⟨0, 12800000000, 0⟩) (⟨0, 12800150000, 0⟩) rfl
   let q895 := Cash.Proof.leaf ⟨0, 12800150000, 0⟩ q13
   have q896 := Cash.Proof.right1 _ _ _ _ _ q894 (@Cash.Proof.aj ℝ q6 q711 q895)
   let q897 := Cash.Proof.node q711 q895
   have q898 := Cash.Proof.right1 _ _ _ _ _ q896 (@Cash.Proof.aj ℝ q6 q869 q897)
   let q899 := Cash.Proof.node q869 q897
   have q900 := Cash.Proof.right1 _ _ _ _ _ q898 (@Cash.Proof.aj ℝ q6 q886 q899)
   let q901 := Cash.Proof.node q558 q878
   have q902 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q558 q878) (@Cash.Proof.aj ℝ q6 q901 q639)
   let q903 := Cash.Proof.node q901 q639
   have q904 := Cash.Proof.left1 _ _ _ _ _ q902 (@Cash.Proof.aj ℝ q6 q524 q903)
   let q905 := Cash.Proof.node q524 q903
   let q906 := Cash.Proof.node q886 q899
   have q907 := Cash.Proof.both _ _ _ _ _ _ _ q904 q900 (@Cash.Proof.aj ℝ q6 q905 q906)
   have q908 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q905 q906) (Cash.Proof.node q693 q537)
   have q909 := Cash.Proof.both _ _ _ _ _ _ _ q907 (@Cash.Proof.ajs ℝ q6 q537 q693) q908
   have q910 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q563 q893 q909
   have q911 := @Cash.Proof.aLeaf ℝ q6 q415 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q912 := @Cash.Proof.cLeaf ℝ q6 q415 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q913 := Cash.Proof.pre (Cash.L.Lg q27) 1 Cash.Proof.eps
   let q914 := Cash.Proof.leaf ⟨1, 0, 0⟩ q913
   have q915 := Cash.Proof.left0 _ _ _ _ _ q912 (@Cash.Proof.azl ℝ q6 q914)
   have q916 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q29) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q27) q179 q911 q915
   have q917 := @Cash.Proof.cLeaf ℝ q6 q913 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q918 := Cash.Proof.both _ _ _ _ _ _ _ q912 q917 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q919 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
   have q920 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q913) rfl
   let q921 := Cash.Proof.leaf ⟨0, 1, 1⟩ q913
   have q922 := Cash.Proof.mulL _ _ _ _ _ _ q919 q920 (@Cash.Proof.aj ℝ q6 q416 q921)
   have q923 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q922 (Cash.L.negD _ _ 4 q918 (Cash.L.packD _ _ q916))
   have q924 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q416 q921) Cash.Proof.Kind.eq q923
   have q925 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 64, 0⟩) (⟨0, 64, 0⟩) (@Cash.Proof.epsR ℝ q6 q415) rfl
   have q926 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 64, 0⟩) (⟨32, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q913) rfl
   let q927 := Cash.Proof.leaf ⟨0, 64, 0⟩ q415
   let q928 := Cash.Proof.leaf ⟨32, 0, 0⟩ q913
   have q929 := Cash.Proof.mulL _ _ _ _ _ _ q925 q926 (@Cash.Proof.aj ℝ q6 q927 q928)
   let q930 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 625 Cash.Proof.eps)
   have q931 := Cash.Proof.preB q394 _ _ _ 625 625 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q932 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q931 rfl
   let q933 := Cash.Proof.pre (Cash.L.Lg q930) 1 Cash.Proof.eps
   have q934 := @Cash.Proof.aLeaf ℝ q6 q933 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q935 := @Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q936 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q399)
   have q937 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q930) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q395) q932 q934 (Cash.Proof.left1 _ _ _ _ _ q935 q936)
   have q938 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨80000, 0, 0⟩) (⟨80000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q399) rfl
   have q939 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨80000, 0, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q933) (@Eq.refl Bool true)
   let q940 := Cash.Proof.leaf ⟨80000, 0, 0⟩ q399
   let q941 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q933
   have q942 := Cash.Proof.mulL _ _ _ _ _ _ q938 q939 (@Cash.Proof.aj ℝ q6 q940 q941)
   have q943 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q937)) q942
   let q944 := Cash.Proof.pre (Cash.L.Lg q268) 1 Cash.Proof.eps
   have q945 := @Cash.Proof.aLeaf ℝ q6 q944 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q946 := @Cash.Proof.cLeaf ℝ q6 q944 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q947 := Cash.Proof.pre (Cash.L.Lg q266) 1 Cash.Proof.eps
   let q948 := Cash.Proof.leaf ⟨1, 0, 0⟩ q947
   have q949 := Cash.Proof.left1 _ _ _ _ _ q946 (@Cash.Proof.azr ℝ q6 q948)
   have q950 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q268) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q266) q372 q945 q949
   have q951 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨25600038399744, 0, 0⟩) (⟨25600038399744, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q947) (@Eq.refl Bool true)
   have q952 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨25600038399744, 0, 0⟩) (⟨0, 51200076799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q944) (@Eq.refl Bool true)
   let q953 := Cash.Proof.leaf ⟨25600038399744, 0, 0⟩ q947
   let q954 := Cash.Proof.leaf ⟨0, 51200076799488, 0⟩ q944
   have q955 := Cash.Proof.mulL _ _ _ _ _ _ q951 q952 (@Cash.Proof.aj ℝ q6 q953 q954)
   have q956 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q950)) q955
   have q957 := Cash.Proof.hadd _ _ _ _ _ q943 q956 (@Cash.Proof.both ℝ _ q940 q941 q953 q954 _ _ _ (@Cash.Proof.aj ℝ _ q940 q953) (@Cash.Proof.aj ℝ _ q941 q954) (@Cash.Proof.aj ℝ _ _ _))
   have q958 := @Cash.Proof.aLeaf ℝ q6 q231 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q959 := @Cash.Proof.cLeaf ℝ q6 q231 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q960 := Cash.Proof.leaf ⟨0, 2, 0⟩ q231
   have q961 := @Cash.Proof.left0 ℝ _ q960 q11 q237 Cash.Proof.z q11 q959 (@Cash.Proof.azl ℝ q6 q11)
   have q962 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q17) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9) q194 q958 q961
   have q963 := Cash.Proof.both _ _ _ _ _ _ _ q959 q208 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q964 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q231) rfl
   have q965 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
   let q966 := Cash.Proof.leaf ⟨0, 1, 1⟩ q10
   have q967 := Cash.Proof.mulL _ _ _ _ _ _ q964 q965 (@Cash.Proof.aj ℝ q6 q232 q966)
   have q968 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q967 (Cash.L.negD _ _ 4 q963 (Cash.L.packD _ _ q962))
   have q969 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q232 q966) Cash.Proof.Kind.eq q968
   have q970 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) (⟨0, 2, 0⟩) (@Cash.Proof.epsR ℝ q6 q231) rfl
   have q971 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q10) rfl
   have q972 := @Cash.Proof.mulL ℝ _ q232 q966 (Cash.Proof.leaf ⟨0, 2, 0⟩ Cash.Proof.eps) q960 q11 (Cash.Proof.node q960 q11) q970 q971 (@Cash.Proof.aj ℝ q6 q960 q11)
   have q973 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q957 (Cash.Proof.heqMul _ _ _ q969 q972) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q960 q11 _ _ _ (@Cash.Proof.aj ℝ _ _ q11) (@Cash.Proof.aj ℝ _ q960 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q974 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q924 q929) q973 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q927 q928 q960 _ _ _ _ (@Cash.Proof.ajs ℝ _ q927 q960) (@Cash.Proof.aj ℝ _ q928 _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   let q975 := Cash.Proof.pre (Cash.L.Lg q599) 1 Cash.Proof.eps
   have q976 := @Cash.Proof.aLeaf ℝ q6 q975 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q977 := @Cash.Proof.cLeaf ℝ q6 q975 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q978 := @Cash.Proof.left1 ℝ _ q591 (Cash.Proof.leaf ⟨0, 2, 0⟩ q975) (Cash.Proof.leaf ⟨2, 0, 0⟩ q975) Cash.Proof.z q591 q977 (@Cash.Proof.azr ℝ q6 q591)
   have q979 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q599) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q586) q627 q976 q978
   have q980 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨12800000000, 0, 0⟩) (⟨12800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q587) rfl
   have q981 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨12800000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q975) (@Eq.refl Bool true)
   let q982 := Cash.Proof.leaf ⟨12800000000, 0, 0⟩ q587
   let q983 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q975
   have q984 := Cash.Proof.mulL _ _ _ _ _ _ q980 q981 (@Cash.Proof.aj ℝ q6 q982 q983)
   have q985 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q979)) q984
   let q987 := Cash.Proof.pre (Cash.L.Lg q66) 1 Cash.Proof.eps
   let q988 := Cash.Proof.leaf ⟨1, 0, 0⟩ q987
   let q989 := Cash.Proof.node (Cash.Proof.node q548 q988) q112
   have q990 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q4) (@Cash.Proof.normAtom ℝ q6 (Real.log q4))
   have q991 := @Cash.Proof.cLeaf ℝ q6 q987 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q992 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q540) (Cash.Proof.leaf ⟨0, 1, 0⟩ q987) q548 q988 Cash.Proof.z Cash.Proof.z Cash.Proof.z q547 q991 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q993 := Cash.Proof.left0 _ _ _ _ _ q992 (@Cash.Proof.azl ℝ q6 q685)
   have q994 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q66) q990 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q64) q79 (@Cash.Proof.ajs ℝ q6 q988 q548) q993
   have q995 := @Cash.L.weaken ℝ _ q64 1 3 rfl (Cash.L.refute _ _ q81)
   have q996 := @Cash.Proof.cLeaf ℝ q6 q987 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q997 := @Cash.Proof.both ℝ _ q548 q988 (Cash.Proof.leaf ⟨0, 1, 0⟩ q540) (Cash.Proof.leaf ⟨0, 1, 0⟩ q987) Cash.Proof.z Cash.Proof.z Cash.Proof.z q541 q996 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q998 := Cash.Proof.both _ _ _ _ _ _ _ q997 q108 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1000 := fun (q986 : Cash.L.D q989 3) => Cash.L.orClash _ _ _ _ q994 q995 (Cash.L.negD _ _ _ q998 q986)
   have q1001 := @Cash.L.unpackD ℝ q6 q989 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1000)
   have q1002 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨30000, 0, 0⟩) (⟨0, 30000, 0⟩) (@Cash.Proof.epsR ℝ q6 q107) rfl
   have q1003 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30000, 0, 0⟩) (⟨30000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q540) rfl
   have q1004 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨30000, 0, 0⟩) (⟨30000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q987) (@Eq.refl Bool true)
   let q1005 := Cash.Proof.leaf ⟨30000, 0, 0⟩ q540
   let q1006 := Cash.Proof.leaf ⟨30000, 0, 0⟩ q987
   have q1007 := Cash.Proof.mulL _ _ _ _ _ _ q1003 q1004 (@Cash.Proof.aj ℝ q6 q1005 q1006)
   let q1008 := Cash.Proof.leaf ⟨0, 30000, 0⟩ q107
   have q1009 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1005 q1006) q1008
   have q1010 := Cash.Proof.heqMul _ _ _ q1001 (Cash.Proof.mulL _ _ _ _ _ _ q1007 q1002 q1009)
   let q1011 := Cash.Proof.node q982 q1006
   have q1012 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q982 q1006) (@Cash.Proof.aj ℝ q6 q1005 q1011)
   let q1013 := Cash.Proof.node q1005 q1011
   have q1014 := Cash.Proof.right0 _ _ _ _ _ q1012 (@Cash.Proof.aj ℝ q6 q1013 q1008)
   have q1015 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1013 q1008) q983
   have q1016 := Cash.Proof.hadd _ _ _ _ _ q985 q1010 (Cash.Proof.left0 _ _ _ _ _ q1014 q1015)
   let q1017 := Cash.Proof.pre (Cash.L.Lg q68) 1 Cash.Proof.eps
   have q1018 := @Cash.Proof.aLeaf ℝ q6 q1017 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1019 := @Cash.Proof.cLeaf ℝ q6 q1017 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1020 := @Cash.Proof.left1 ℝ _ q988 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1017) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1017) Cash.Proof.z q988 q1019 (@Cash.Proof.azr ℝ q6 q988)
   have q1021 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q66) q75 q1018 q1020
   have q1022 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 30000, 0⟩) (⟨0, 30000, 0⟩) (@Cash.Proof.epsR ℝ q6 q987) rfl
   have q1023 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 30000, 0⟩) (⟨60000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1017) (@Eq.refl Bool true)
   let q1024 := Cash.Proof.leaf ⟨60000, 0, 0⟩ q1017
   have q1025 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 30000, 0⟩ q987) q1024
   have q1026 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1021)) (Cash.Proof.mulL _ _ _ _ _ _ q1022 q1023 q1025)
   have q1027 := @Cash.Proof.cLeaf ℝ q6 q987 (⟨30000, 0, 0⟩) (⟨0, 30000, 0⟩) rfl
   have q1028 := @Cash.Proof.left1 ℝ _ q982 q1006 (Cash.Proof.leaf ⟨0, 30000, 0⟩ q987) Cash.Proof.z q982 q1027 (@Cash.Proof.azr ℝ q6 q982)
   have q1029 := Cash.Proof.right0 _ _ _ _ _ q1028 (@Cash.Proof.aj ℝ q6 q982 q1024)
   let q1030 := Cash.Proof.node q982 q1024
   have q1031 := Cash.Proof.left1 _ _ _ _ _ q1029 (@Cash.Proof.aj ℝ q6 q1005 q1030)
   let q1032 := Cash.Proof.node q1005 q1030
   have q1033 := Cash.Proof.left0 _ _ _ _ _ q1031 (@Cash.Proof.aj ℝ q6 q1032 q1008)
   have q1034 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1032 q1008) q983
   have q1035 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1016 q1026 (Cash.Proof.left0 _ _ _ _ _ q1033 q1034)
   let q1036 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 1562 Cash.Proof.eps)
   let q1037 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 3124 Cash.Proof.eps)
   have q1038 := Cash.Proof.preB q243 _ _ _ 1562 1562 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1039 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1038 rfl
   let q1040 := Cash.Proof.pre (Cash.L.Lg q1036) 1 Cash.Proof.eps
   have q1041 := @Cash.Proof.aLeaf ℝ q6 q1040 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1042 := @Cash.Proof.cLeaf ℝ q6 q1040 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1043 := Cash.Proof.pre (Cash.L.Lg q1037) 1 Cash.Proof.eps
   let q1044 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1043
   have q1045 := Cash.Proof.left1 _ _ _ _ _ q1042 (@Cash.Proof.azr ℝ q6 q1044)
   have q1046 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1036) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1037) q1039 q1041 q1045
   have q1047 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3200004799968, 0, 0⟩) (⟨3200004799968, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1043) (@Eq.refl Bool true)
   have q1048 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨3200004799968, 0, 0⟩) (⟨0, 6400009599936, 0⟩) (@Cash.Proof.epsR ℝ q6 q1040) (@Eq.refl Bool true)
   let q1049 := Cash.Proof.leaf ⟨3200004799968, 0, 0⟩ q1043
   let q1050 := Cash.Proof.leaf ⟨0, 6400009599936, 0⟩ q1040
   have q1051 := Cash.Proof.mulL _ _ _ _ _ _ q1047 q1048 (@Cash.Proof.aj ℝ q6 q1049 q1050)
   have q1052 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1046)) q1051
   let q1053 := Cash.Proof.node q1030 q1049
   have q1054 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1030 q1049) (@Cash.Proof.aj ℝ q6 q1005 q1053)
   let q1055 := Cash.Proof.node q1005 q1053
   have q1056 := Cash.Proof.left0 _ _ _ _ _ q1054 (@Cash.Proof.aj ℝ q6 q1055 q1008)
   have q1057 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1055 q1008) (Cash.Proof.node q983 q1050)
   have q1058 := Cash.Proof.both _ _ _ _ _ _ _ q1056 (@Cash.Proof.aj ℝ q6 q983 q1050) q1057
   have q1059 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q1035 q1052 q1058
   let q1060 := Cash.Proof.node q928 (Cash.Proof.node (Cash.Proof.node q940 q953) q11)
   let q1061 := Cash.Proof.node q1060 q1053
   have q1062 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1060 q1053) (@Cash.Proof.aj ℝ q6 q1005 q1061)
   let q1063 := Cash.Proof.node q960 q927
   let q1064 := Cash.Proof.node q1005 q1061
   have q1065 := Cash.Proof.left1 _ _ _ _ _ q1062 (@Cash.Proof.aj ℝ q6 q1063 q1064)
   let q1066 := Cash.Proof.node q1063 q1064
   have q1067 := Cash.Proof.right0 _ _ _ _ _ q1065 (@Cash.Proof.aj ℝ q6 q1066 q1008)
   let q1068 := Cash.Proof.node q1050 q954
   have q1069 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q954 q1050) (@Cash.Proof.aj ℝ q6 q941 q1068)
   let q1070 := Cash.Proof.node q941 q1068
   have q1071 := Cash.Proof.right1 _ _ _ _ _ q1069 (@Cash.Proof.aj ℝ q6 q983 q1070)
   have q1072 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1066 q1008) (Cash.Proof.node q983 q1070)
   have q1073 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q974 q1059 (Cash.Proof.both _ _ _ _ _ _ _ q1067 q1071 q1072)
   have q1074 := @Cash.Proof.aLeaf ℝ q6 q540 (⟨0, 150000, 0⟩) (⟨30000, 0, 0⟩) (⟨0, 120000, 0⟩) rfl
   let q1075 := Cash.Proof.leaf ⟨0, 120000, 0⟩ q540
   have q1076 := Cash.Proof.left1 _ _ _ _ _ q1074 (@Cash.Proof.aj ℝ q6 q536 q1075)
   let q1077 := Cash.Proof.node q536 q1075
   have q1078 := Cash.Proof.left1 _ _ _ _ _ q1076 (@Cash.Proof.aj ℝ q6 q525 q1077)
   let q1079 := Cash.Proof.node q525 q1077
   have q1080 := Cash.Proof.left0 _ _ _ _ _ q1078 (@Cash.Proof.aj ℝ q6 q1079 q878)
   have q1081 := @Cash.Proof.cLeaf ℝ q6 q587 (⟨0, 12800000000, 0⟩) (⟨12800000000, 0, 0⟩) rfl
   have q1082 := @Cash.Proof.right0 ℝ _ q982 q1024 q639 Cash.Proof.z q1024 q1081 (@Cash.Proof.azl ℝ q6 q1024)
   let q1083 := Cash.Proof.node q1024 q1049
   have q1084 := @Cash.Proof.right0 ℝ _ q1030 q1049 q639 q1024 q1083 q1082 (@Cash.Proof.aj ℝ q6 q1024 q1049)
   have q1085 := Cash.Proof.right1 _ _ _ _ _ q1084 (@Cash.Proof.aj ℝ q6 q1060 q1083)
   have q1086 := Cash.Proof.both _ _ _ _ _ _ _ q1080 q1085 (@Cash.Proof.aj ℝ _ _ _)
   let q1087 := Cash.Proof.node q1063 q524
   let q1088 := Cash.Proof.node (Cash.Proof.node q1079 q878) (Cash.Proof.node q1060 q1083)
   have q1089 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q524 q1063) q1086 (@Cash.Proof.aj ℝ q6 q1087 q1088)
   have q1090 := @Cash.Proof.aLeaf ℝ q6 q107 (⟨40000, 0, 0⟩) (⟨0, 30000, 0⟩) (⟨10000, 0, 0⟩) rfl
   let q1091 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q107
   have q1092 := Cash.Proof.left1 _ _ _ _ _ q1090 (@Cash.Proof.aj ℝ q6 q855 q1091)
   let q1093 := Cash.Proof.node q855 q1091
   have q1094 := Cash.Proof.left0 _ _ _ _ _ q1092 (@Cash.Proof.aj ℝ q6 q1093 q882)
   let q1095 := Cash.Proof.node q1093 q882
   have q1096 := Cash.Proof.left0 _ _ _ _ _ q1094 (@Cash.Proof.aj ℝ q6 q1095 q899)
   have q1097 := Cash.Proof.both _ _ _ _ _ _ _ q1089 q1096 (@Cash.Proof.aj ℝ _ _ _)
   let q1098 := Cash.Proof.node q983 q537
   have q1099 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q537 q983) (@Cash.Proof.aj ℝ q6 q693 q1098)
   let q1100 := Cash.Proof.node q693 q1098
   have q1101 := Cash.Proof.right0 _ _ _ _ _ q1099 (@Cash.Proof.aj ℝ q6 q1100 q1070)
   have q1102 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.node q1087 q1088) (Cash.Proof.node q1095 q899)) (Cash.Proof.node q1100 q1070)
   have q1103 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q910 q1073 (Cash.Proof.both _ _ _ _ _ _ _ q1097 q1101 q1102)
   have q1104 := @Cash.Proof.cLeaf ℝ q6 q415 (⟨64, 0, 0⟩) (⟨0, 64, 0⟩) rfl
   have q1105 := @Cash.Proof.left1 ℝ _ q408 q421 q927 Cash.Proof.z q408 q1104 (@Cash.Proof.azr ℝ q6 q408)
   have q1106 := @Cash.Proof.cLeaf ℝ q6 q231 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q1107 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨42750533624899993343776673363961, 0, 4464249⟩ Cash.Proof.eps)
   have q1108 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨42750533624899993343776673363961, 0, 4464249⟩ Cash.Proof.eps) q388
   have q1109 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1106 q1107) q1108
   let q1110 := Cash.Proof.node (Cash.Proof.leaf ⟨42750533624899993343776673363961, 0, 4464249⟩ Cash.Proof.eps) q388
   have q1111 := Cash.Proof.both _ _ _ _ _ _ _ q1109 q1105 (@Cash.Proof.aj ℝ q6 q1110 q408)
   have q1112 := @Cash.Proof.cLeaf ℝ q6 q461 (⟨1280000, 0, 0⟩) (⟨0, 1280000, 0⟩) rfl
   have q1113 := @Cash.Proof.left1 ℝ _ q450 q467 q524 Cash.Proof.z q450 q1112 (@Cash.Proof.azr ℝ q6 q450)
   let q1114 := Cash.Proof.node q1110 q408
   have q1115 := Cash.Proof.both _ _ _ _ _ _ _ q1111 q1113 (@Cash.Proof.aj ℝ q6 q1114 q450)
   let q1116 := Cash.Proof.node q1114 q450
   have q1117 := Cash.Proof.left0 _ _ _ _ _ q1115 (@Cash.Proof.aj ℝ q6 q1116 q494)
   have q1118 := @Cash.Proof.cLeaf ℝ q6 q412 (⟨0, 128, 0⟩) (⟨128, 0, 0⟩) rfl
   have q1119 := @Cash.Proof.right1 ℝ _ q858 q868 q422 Cash.Proof.z q858 q1118 (@Cash.Proof.azr ℝ q6 q858)
   have q1120 := @Cash.Proof.right1 ℝ _ q668 q875 q422 q858 (Cash.Proof.node q668 q858) q1119 (@Cash.Proof.aj ℝ q6 q668 q858)
   have q1121 := @Cash.Proof.aj ℝ q6 q1079 (Cash.Proof.node q668 q858)
   have q1122 := @Cash.Proof.cLeaf ℝ q6 q399 (⟨0, 80000, 0⟩) (⟨80000, 0, 0⟩) rfl
   have q1123 := @Cash.Proof.right0 ℝ _ q940 q953 q409 Cash.Proof.z q953 q1122 (@Cash.Proof.azl ℝ q6 q953)
   let q1124 := Cash.Proof.node q953 q11
   have q1125 := @Cash.Proof.right0 ℝ _ (Cash.Proof.node q940 q953) q11 q409 q953 q1124 q1123 (@Cash.Proof.aj ℝ q6 q953 q11)
   have q1126 := Cash.Proof.right1 _ _ _ _ _ q1125 (@Cash.Proof.aj ℝ q6 q928 q1124)
   have q1127 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q928 q1124) q1083
   have q1128 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1120 q1121) (Cash.Proof.right0 _ _ _ _ _ q1126 q1127) (@Cash.Proof.aj ℝ _ _ _)
   have q1129 := Cash.Proof.both _ _ _ _ _ _ _ q1117 q1128 (@Cash.Proof.aj ℝ _ _ _)
   let q1130 := Cash.Proof.node q1091 q390
   have q1131 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q390 q1091) (@Cash.Proof.aj ℝ q6 q389 q1130)
   let q1132 := Cash.Proof.node q389 q1130
   have q1133 := Cash.Proof.right1 _ _ _ _ _ q1131 (@Cash.Proof.aj ℝ q6 q855 q1132)
   let q1134 := Cash.Proof.node q855 q1132
   have q1135 := Cash.Proof.right0 _ _ _ _ _ q1133 (@Cash.Proof.aj ℝ q6 q1134 q882)
   have q1136 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 51200000000, 0⟩) (⟨0, 12800150000, 0⟩) (⟨0, 64000150000, 0⟩) rfl
   let q1137 := Cash.Proof.leaf ⟨0, 64000150000, 0⟩ q13
   have q1138 := Cash.Proof.right1 _ _ _ _ _ q1136 (@Cash.Proof.aj ℝ q6 q711 q1137)
   let q1139 := Cash.Proof.node q711 q1137
   have q1140 := Cash.Proof.right1 _ _ _ _ _ q1138 (@Cash.Proof.aj ℝ q6 q869 q1139)
   have q1141 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1134 q882) (Cash.Proof.node q869 q1139)
   have q1142 := Cash.Proof.both _ _ _ _ _ _ _ q1129 (Cash.Proof.both _ _ _ _ _ _ _ q1135 q1140 q1141) (@Cash.Proof.aj ℝ _ _ _)
   let q1143 := Cash.Proof.node q468 q983
   have q1144 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q468 q983) (@Cash.Proof.aj ℝ q6 q1143 q537)
   let q1145 := Cash.Proof.node q451 q693
   let q1146 := Cash.Proof.node q1143 q537
   have q1147 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q451 q693) q1144 (@Cash.Proof.aj ℝ q6 q1145 q1146)
   have q1148 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1145 q1146) (Cash.Proof.node q433 q1070)
   have q1149 := Cash.Proof.both _ _ _ _ _ _ _ q1147 (@Cash.Proof.aj ℝ q6 q433 q1070) q1148
   have q1150 := Cash.Proof.both _ _ _ _ _ _ _ q1142 q1149 (@Cash.Proof.aj ℝ _ _ _)
   have q1151 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q504 q1103 q1150
   let q1152 := Cash.Proof.pre (Cash.L.Lg q733) 1 Cash.Proof.eps
   have q1153 := @Cash.Proof.aLeaf ℝ q6 q1152 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1154 := @Cash.Proof.cLeaf ℝ q6 q1152 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1155 := @Cash.Proof.left1 ℝ _ q723 (Cash.Proof.leaf ⟨0, 2, 0⟩ q1152) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1152) Cash.Proof.z q723 q1154 (@Cash.Proof.azr ℝ q6 q723)
   have q1156 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q733) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q718) q844 q1153 q1155
   have q1157 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10240000, 0, 0⟩) (⟨10240000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q719) rfl
   have q1158 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10240000, 0, 0⟩) (⟨0, 20480000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1152) (@Eq.refl Bool true)
   let q1159 := Cash.Proof.leaf ⟨10240000, 0, 0⟩ q719
   let q1160 := Cash.Proof.leaf ⟨0, 20480000, 0⟩ q1152
   have q1161 := Cash.Proof.mulL _ _ _ _ _ _ q1157 q1158 (@Cash.Proof.aj ℝ q6 q1159 q1160)
   have q1162 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1156)) q1161
   let q1164 := Cash.Proof.pre (Cash.L.Lg q284) 1 Cash.Proof.eps
   let q1165 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1164
   let q1166 := Cash.Proof.pre (Cash.L.Lg q286) 1 Cash.Proof.eps
   let q1167 := Cash.Proof.node (Cash.Proof.node q1165 q250) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1166)
   let q1168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1166
   have q1169 := Cash.Proof.left1 _ _ _ _ _ q258 (@Cash.Proof.azr ℝ q6 q1165)
   have q1170 := @Cash.Proof.cLeaf ℝ q6 q1166 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1171 := Cash.Proof.both _ _ _ _ _ _ _ q1169 q1170 (@Cash.Proof.azr ℝ q6 q1165)
   have q1172 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q286) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q284) q336
     (@Cash.Proof.ajs ℝ q6 q1168 q257) q1171
   have q1173 := @Cash.L.weaken ℝ _ q284 1 3 rfl (Cash.L.refute _ _ q338)
   have q1174 := fun (q1163 : Cash.L.D q1167 3) => Cash.L.orClash _ _ _ _ q1172 q1173 q1163
   have q1175 := @Cash.L.unpackD ℝ q6 q1167 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1174)
   have q1176 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3276804915167232, 0, 0⟩) (⟨0, 3276804915167232, 0⟩) (@Cash.Proof.epsR ℝ q6 q1166) rfl
   have q1177 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨3276804915167232, 0, 0⟩) (⟨3276804915167232, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1164) (@Eq.refl Bool true)
   have q1178 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨3276804915167232, 0, 0⟩) (⟨0, 3276804915167232, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   let q1179 := Cash.Proof.leaf ⟨3276804915167232, 0, 0⟩ q1164
   let q1180 := Cash.Proof.leaf ⟨0, 3276804915167232, 0⟩ q249
   have q1181 := Cash.Proof.mulL _ _ _ _ _ _ q1177 q1178 (@Cash.Proof.aj ℝ q6 q1179 q1180)
   let q1182 := Cash.Proof.leaf ⟨0, 3276804915167232, 0⟩ q1166
   have q1183 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1179 q1180) q1182
   have q1184 := Cash.Proof.heqMul _ _ _ q1175 (Cash.Proof.mulL _ _ _ _ _ _ q1181 q1176 q1183)
   have q1185 := Cash.Proof.hadd _ _ _ _ _ q1162 q1184 (@Cash.Proof.both ℝ _ q1159 q1160 _ q1182 _ _ _ (@Cash.Proof.right0 ℝ _ q1179 q1180 q1159 _ _ (@Cash.Proof.aj ℝ _ q1159 q1179) (@Cash.Proof.aj ℝ _ _ q1180))
     (@Cash.Proof.ajs ℝ _ q1160 q1182) (@Cash.Proof.aj ℝ _ _ _))
   have q1188 := fun (q1186 : Cash.L.D q328 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) q299 q301 q327 _ _ _ _ (@Cash.L.topD ℝ q6 q248) q304 q323 q1186 rfl
   have q1189 := @Cash.L.unpackD ℝ q6 q328 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1188)
   have q1190 := @Cash.Proof.hpos ℝ q6 (⟨10000014999900000, 0, 0⟩) rfl
   have q1191 := Cash.Proof.mLeaf _ _ _ (⟨0, 6, 0⟩) (⟨10000014999900000, 0, 0⟩) (⟨0, 60000089999400000, 0⟩) q219 rfl
   have q1192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000014999900000, 0, 0⟩) (⟨10000014999900000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q1193 := @Cash.Proof.epsR ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q1194 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000014999900000, 0, 0⟩) (⟨0, 10000014999900000, 0⟩) q1193 (@Eq.refl Bool true)
   let q1195 := Cash.Proof.leaf ⟨10000014999900000, 0, 0⟩ q249
   have q1196 := @Cash.Proof.aj ℝ q6 q1195 (Cash.Proof.leaf ⟨0, 10000014999900000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1197 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1195 (Cash.Proof.leaf ⟨0, 10000014999900000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) (Cash.Proof.leaf ⟨0, 60000089999400000, 0⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1198 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ q1192 q1194 q1196) q1191 q1197
   let q1199 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 6250 Cash.Proof.eps)
   let q1200 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 12500 Cash.Proof.eps)
   have q1201 := Cash.Proof.preB q243 _ _ _ 6250 6250 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1202 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1201 rfl
   let q1203 := Cash.Proof.pre (Cash.L.Lg q1199) 1 Cash.Proof.eps
   have q1204 := @Cash.Proof.aLeaf ℝ q6 q1203 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1205 := @Cash.Proof.cLeaf ℝ q6 q1203 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1206 := Cash.Proof.pre (Cash.L.Lg q1200) 1 Cash.Proof.eps
   let q1207 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1206
   have q1208 := Cash.Proof.left1 _ _ _ _ _ q1205 (@Cash.Proof.azr ℝ q6 q1207)
   have q1209 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1199) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1200) q1202 q1204 q1208
   have q1210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800001199992, 0, 0⟩) (⟨800001199992, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1206) (@Eq.refl Bool true)
   have q1211 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨800001199992, 0, 0⟩) (⟨0, 1600002399984, 0⟩) (@Cash.Proof.epsR ℝ q6 q1203) (@Eq.refl Bool true)
   let q1212 := Cash.Proof.leaf ⟨800001199992, 0, 0⟩ q1206
   let q1213 := Cash.Proof.leaf ⟨0, 1600002399984, 0⟩ q1203
   have q1214 := Cash.Proof.mulL _ _ _ _ _ _ q1210 q1211 (@Cash.Proof.aj ℝ q6 q1212 q1213)
   have q1215 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1209)) q1214
   let q1217 := Cash.Proof.pre (Cash.L.Lg q59) 1 Cash.Proof.eps
   let q1218 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1217
   let q1219 := Cash.Proof.pre (Cash.L.Lg q55) 1 Cash.Proof.eps
   let q1220 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1219
   let q1221 := Cash.Proof.pre (Real.log q50) 1 Cash.Proof.eps
   let q1222 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1221
   let q1223 := Cash.Proof.node (Cash.Proof.node q1218 q1220) q1222
   have q1224 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q50) (@Cash.Proof.normAtom ℝ q6 (Real.log q50))
   have q1225 := @Cash.Proof.cLeaf ℝ q6 q1221 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1226 := @Cash.Proof.cLeaf ℝ q6 q1217 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1227 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1219
   have q1228 := Cash.Proof.left0 _ _ _ _ _ q1226 (@Cash.Proof.azl ℝ q6 q1227)
   have q1229 := Cash.Proof.both _ _ _ _ _ _ _ q1228 q1225 (@Cash.Proof.azr ℝ q6 q1227)
   have q1230 := Cash.L.prodLinked _ _ _ _ _ _ _ _ q1224 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q59) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) q91 (@Cash.Proof.ajs ℝ q6 q1222 q1218) q1229
   have q1231 := @Cash.L.weaken ℝ _ q55 1 3 rfl (Cash.L.refute _ _ q93)
   have q1232 := @Cash.Proof.cLeaf ℝ q6 q1221 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1233 := @Cash.Proof.cLeaf ℝ q6 q1217 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1234 := @Cash.Proof.cLeaf ℝ q6 q1219 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1235 := @Cash.Proof.both ℝ _ q1218 q1220 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1217) q1227 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1233 q1234 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1236 := Cash.Proof.both _ _ _ _ _ _ _ q1235 q1232 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1238 := fun (q1216 : Cash.L.D q1223 3) => Cash.L.orClash _ _ _ _ q1230 q1231 (Cash.L.negD _ _ _ q1236 q1216)
   have q1239 := @Cash.L.unpackD ℝ q6 q1223 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1238)
   have q1240 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1221) (@Eq.refl Bool true)
   have q1241 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1217) (@Eq.refl Bool true)
   have q1242 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1219) (@Eq.refl Bool true)
   let q1243 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q1217
   let q1244 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q1219
   have q1245 := Cash.Proof.mulL _ _ _ _ _ _ q1241 q1242 (@Cash.Proof.aj ℝ q6 q1243 q1244)
   let q1246 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q1221
   have q1247 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1243 q1244) q1246
   have q1248 := Cash.Proof.heqMul _ _ _ q1239 (Cash.Proof.mulL _ _ _ _ _ _ q1245 q1240 q1247)
   have q1249 := Cash.Proof.hadd _ _ _ _ _ q1215 q1248 (@Cash.Proof.right0 ℝ _ _ q1246 _ _ _ (@Cash.Proof.both ℝ _ q1212 q1213 q1243 q1244 _ _ _ (@Cash.Proof.aj ℝ _ q1212 q1243) (@Cash.Proof.ajs ℝ _ q1213 q1244) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ q1246))
   have q1250 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ (Cash.Proof.hmul _ _ _ _ _ q1189 q1190 q1198) q1249 (@Cash.Proof.both ℝ _ _ _ _ q1246 _ _ _ (@Cash.Proof.both ℝ _ q1195 _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ q1195 _)
     (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.ajs ℝ _ _ q1246) (@Cash.Proof.aj ℝ _ _ _))
   have q1255 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q109) (@Eq.refl Bool true)
   have q1256 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q107) rfl
   let q1257 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q109
   let q1258 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q107
   have q1259 := Cash.Proof.mulL _ _ _ _ _ _ q1255 q1256 (@Cash.Proof.aj ℝ q6 q1257 q1258)
   have q1261 := @Cash.Proof.aLeaf ℝ q6 q947 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1262 := @Cash.Proof.cLeaf ℝ q6 q947 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1263 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q947) q256 (Cash.Proof.leaf ⟨2, 0, 0⟩ q947) Cash.Proof.z q256 q1262 (@Cash.Proof.azl ℝ q6 q256)
   have q1264 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q266) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q251) q376 q1261 q1263
   have q1265 := @Cash.Proof.cLeaf ℝ q6 q252 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1266 := Cash.Proof.both _ _ _ _ _ _ _ q1262 q1265 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1267 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q947) rfl
   have q1268 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q252) rfl
   let q1269 := Cash.Proof.leaf ⟨0, 1, 1⟩ q252
   have q1270 := Cash.Proof.mulL _ _ _ _ _ _ q1267 q1268 (@Cash.Proof.aj ℝ q6 q948 q1269)
   have q1271 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1270 (Cash.L.negD _ _ 4 q1266 (Cash.L.packD _ _ q1264))
   have q1272 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q948 q1269) Cash.Proof.Kind.eq q1271
   have q1273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600038399744, 0⟩) (⟨0, 25600038399744, 0⟩) (@Cash.Proof.epsR ℝ q6 q947) rfl
   have q1274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 25600038399744, 0⟩) (⟨12800019199872, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q252) rfl
   let q1275 := Cash.Proof.leaf ⟨0, 25600038399744, 0⟩ q947
   let q1276 := Cash.Proof.leaf ⟨12800019199872, 0, 0⟩ q252
   have q1277 := Cash.Proof.mulL _ _ _ _ _ _ q1273 q1274 (@Cash.Proof.aj ℝ q6 q1275 q1276)
   let q1279 := Cash.Proof.node q1212 q1243
   let q1280 := Cash.Proof.node q1195 q1279
   let q1281 := Cash.Proof.node q1258 q1276
   let q1282 := Cash.Proof.node q1280 q1281
   let q1283 := Cash.Proof.node (Cash.Proof.node q1244 q1213) (Cash.Proof.leaf ⟨0, 10000014999900000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1284 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1280 q1281) (@Cash.Proof.aj ℝ q6 q1282 q1283)
   let q1285 := Cash.Proof.node q1257 q1275
   let q1286 := Cash.Proof.node q1282 q1283
   have q1287 := Cash.Proof.right1 _ _ _ _ _ q1284 (@Cash.Proof.aj ℝ q6 q1285 q1286)
   let q1288 := Cash.Proof.node q1246 (Cash.Proof.leaf ⟨0, 60000089999400000, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1289 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1285 q1286) q1288
   have q1291 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨0, 3276804915167232, 0⟩) (⟨10000014999900000, 0, 0⟩) (⟨6723210084732768, 0, 0⟩) rfl
   let q1292 := Cash.Proof.leaf ⟨6723210084732768, 0, 0⟩ q249
   have q1293 := Cash.Proof.right0 _ _ _ _ _ q1291 (@Cash.Proof.aj ℝ q6 q1292 q1279)
   let q1294 := Cash.Proof.node q1292 q1279
   have q1295 := Cash.Proof.right0 _ _ _ _ _ q1293 (@Cash.Proof.aj ℝ q6 q1294 q1281)
   let q1296 := Cash.Proof.node q1159 q1179
   let q1297 := Cash.Proof.node q1294 q1281
   have q1298 := Cash.Proof.left1 _ _ _ _ _ q1295 (@Cash.Proof.aj ℝ q6 q1296 q1297)
   let q1299 := Cash.Proof.node q1296 q1297
   have q1300 := Cash.Proof.right0 _ _ _ _ _ q1298 (@Cash.Proof.aj ℝ q6 q1299 q1283)
   let q1301 := Cash.Proof.node q1299 q1283
   have q1302 := Cash.Proof.right1 _ _ _ _ _ q1300 (@Cash.Proof.aj ℝ q6 q1285 q1301)
   let q1303 := Cash.Proof.node q1182 q1160
   let q1304 := Cash.Proof.node q1288 q1303
   have q1305 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1285 q1301) q1304
   have q1306 := Cash.Proof.both _ _ _ _ _ _ _ q1302 (@Cash.Proof.ajs ℝ q6 q1303 q1288) q1305
   let q1309 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q243 3125 Cash.Proof.eps)
   let q1310 := Cash.Proof.pre (Cash.L.Lg q1309) 1 Cash.Proof.eps
   let q1311 := Cash.Proof.node q1044 (Cash.Proof.node q257 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1310))
   have q1312 := Cash.Proof.preB q243 _ _ _ 3124 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1313 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1312 rfl
   have q1314 := @Cash.Proof.cLeaf ℝ q6 q1043 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1315 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1310
   have q1316 := Cash.Proof.left0 _ _ _ _ _ q258 (@Cash.Proof.azl ℝ q6 q1315)
   have q1317 := Cash.Proof.both _ _ _ _ _ _ _ q1314 q1316 (@Cash.Proof.azl ℝ q6 q1315)
   have q1318 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1037) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1309) q1313
     (@Cash.Proof.aj ℝ q6 q1044 q257) q1317
   have q1322 := Cash.Proof.preB q243 _ _ _ 781 781 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1323 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1322 rfl
   have q1325 := fun (q1321 : Cash.L.D q1036 6) => Cash.L.Product.conflict _ _ _ q1323 _ _ _ (Cash.L.refute _ _ q380) (Cash.L.refute _ _ q380) q1321 (@Eq.refl Bool true)
   have q1327 := fun (q1320 : Cash.L.D q1037 6) => Cash.L.Product.conflict _ _ _ q1039 _ _ _ (Cash.L.refute _ _ q1325) (Cash.L.refute _ _ q1325) q1320 rfl
   have q1329 := fun (q1319 : Cash.L.D q1309 6) => Cash.L.Product.conflict _ _ _ q1313 _ _ _ (Cash.L.refute _ _ q1327) (Cash.L.refute _ _ q330) q1319 rfl
   have q1330 := @Cash.L.weaken ℝ _ q1309 1 3 rfl (Cash.L.refute _ _ q1329)
   have q1331 := @Cash.Proof.cLeaf ℝ q6 q1043 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1332 := @Cash.Proof.cLeaf ℝ q6 q249 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1333 := @Cash.Proof.cLeaf ℝ q6 q1310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1334 := Cash.Proof.both _ _ _ _ _ _ _ q1332 q1333 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1335 := Cash.Proof.both _ _ _ _ _ _ _ q1331 q1334 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1337 := fun (q1308 : Cash.L.D q1311 3) => Cash.L.orClash _ _ _ _ q1318 q1330 (Cash.L.negD _ _ _ q1335 q1308)
   have q1338 := @Cash.L.unpackD ℝ q6 q1311 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1337)
   have q1339 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200004799968, 0⟩) (⟨0, 3200004799968, 0⟩) (@Cash.Proof.epsR ℝ q6 q1043) rfl
   have q1340 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200004799968, 0⟩) (⟨0, 3200004799968, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q1341 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3200004799968, 0⟩) (⟨3200004799968, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1310) rfl
   have q1342 := Cash.Proof.mulL _ _ _ _ _ _ q1340 q1341 (@Cash.Proof.aj ℝ _ _ _)
   let q1343 := Cash.Proof.leaf ⟨0, 3200004799968, 0⟩ q1043
   let q1344 := Cash.Proof.leaf ⟨0, 3200004799968, 0⟩ q249
   let q1345 := Cash.Proof.leaf ⟨3200004799968, 0, 0⟩ q1310
   have q1346 := @Cash.Proof.aj ℝ q6 q1343 (Cash.Proof.node q1344 q1345)
   have q1347 := Cash.Proof.heqMul _ _ _ q1338 (Cash.Proof.mulL _ _ _ _ _ _ q1339 q1342 q1346)
   let q1348 := Cash.Proof.pre (Cash.L.Lg q47) 1 Cash.Proof.eps
   have q1349 := @Cash.Proof.aLeaf ℝ q6 q1348 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1350 := @Cash.Proof.cLeaf ℝ q6 q1348 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1351 := Cash.Proof.pre (Cash.L.Lg q45) 1 Cash.Proof.eps
   let q1352 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1351
   have q1353 := Cash.Proof.left1 _ _ _ _ _ q1350 (@Cash.Proof.azr ℝ q6 q1352)
   have q1354 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) q156 q1349 q1353
   have q1355 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨2048, 0, 0⟩) (⟨2048, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1351) (@Eq.refl Bool true)
   have q1356 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨2048, 0, 0⟩) (⟨0, 4096, 0⟩) (@Cash.Proof.epsR ℝ q6 q1348) (@Eq.refl Bool true)
   let q1357 := Cash.Proof.leaf ⟨2048, 0, 0⟩ q1351
   let q1358 := Cash.Proof.leaf ⟨0, 4096, 0⟩ q1348
   have q1359 := Cash.Proof.mulL _ _ _ _ _ _ q1355 q1356 (@Cash.Proof.aj ℝ q6 q1357 q1358)
   have q1360 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1354)) q1359
   let q1361 := Cash.Proof.node q1345 q1357
   have q1362 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1345 q1357) (@Cash.Proof.aj ℝ q6 q1344 q1361)
   let q1363 := Cash.Proof.node q1344 q1361
   have q1364 := Cash.Proof.left1 _ _ _ _ _ q1362 (@Cash.Proof.aj ℝ q6 q1343 q1363)
   have q1365 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1343 q1363) q1358
   have q1366 := Cash.Proof.hadd _ _ _ _ _ q1347 q1360 (Cash.Proof.right0 _ _ _ _ _ q1364 q1365)
   have q1369 := fun (q1367 : Cash.L.D q834 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q738) q832 q833 _ _ 5 _ (@Cash.L.topD ℝ q6 q651)
     (Cash.L.refute _ _ q825) q831 q1367 rfl
   have q1370 := @Cash.L.unpackD ℝ q6 q834 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1369)
   have q1371 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   have q1372 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q816) rfl
   have q1373 := Cash.Proof.mulL _ _ _ _ _ _ q1371 q1372 (@Cash.Proof.aj ℝ _ _ _)
   have q1374 := Cash.Proof.hmul _ _ _ _ _ q1370 (@Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 0⟩) rfl) q1373
   let q1375 := Cash.Proof.leaf ⟨100000000, 0, 0⟩ q655
   let q1376 := Cash.Proof.node q1361 q1375
   have q1377 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1361 q1375) (@Cash.Proof.aj ℝ q6 q1344 q1376)
   let q1378 := Cash.Proof.node q1344 q1376
   have q1379 := Cash.Proof.left1 _ _ _ _ _ q1377 (@Cash.Proof.aj ℝ q6 q1343 q1378)
   let q1380 := Cash.Proof.leaf ⟨0, 100000000, 0⟩ q816
   let q1381 := Cash.Proof.node q1358 q1380
   have q1382 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1343 q1378) q1381
   have q1383 := Cash.Proof.both _ _ _ _ _ _ _ q1379 (@Cash.Proof.aj ℝ q6 q1358 q1380) q1382
   have q1384 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q1366 q1374 q1383
   have q1385 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨6723210084732768, 0, 0⟩) (⟨0, 3200004799968, 0⟩) (⟨6720010079932800, 0, 0⟩) rfl
   let q1386 := Cash.Proof.leaf ⟨6720010079932800, 0, 0⟩ q249
   have q1387 := Cash.Proof.left0 _ _ _ _ _ q1385 (@Cash.Proof.aj ℝ q6 q1386 q1279)
   let q1388 := Cash.Proof.node q1386 q1279
   have q1389 := Cash.Proof.left0 _ _ _ _ _ q1387 (@Cash.Proof.aj ℝ q6 q1388 q1281)
   let q1390 := Cash.Proof.node q1388 q1281
   have q1391 := Cash.Proof.left1 _ _ _ _ _ q1389 (@Cash.Proof.aj ℝ q6 q1296 q1390)
   let q1392 := Cash.Proof.node q1296 q1390
   have q1393 := Cash.Proof.right0 _ _ _ _ _ q1391 (@Cash.Proof.aj ℝ q6 q1392 q1376)
   let q1394 := Cash.Proof.node q1392 q1376
   have q1395 := Cash.Proof.left0 _ _ _ _ _ q1393 (@Cash.Proof.aj ℝ q6 q1394 q1283)
   let q1396 := Cash.Proof.node q1275 q1343
   have q1397 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1275 q1343) (@Cash.Proof.aj ℝ q6 q1257 q1396)
   let q1398 := Cash.Proof.node q1257 q1396
   let q1399 := Cash.Proof.node q1394 q1283
   have q1400 := Cash.Proof.both _ _ _ _ _ _ _ q1397 q1395 (@Cash.Proof.aj ℝ q6 q1398 q1399)
   have q1401 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1398 q1399) (Cash.Proof.node q1381 q1304)
   have q1402 := Cash.Proof.both _ _ _ _ _ _ _ q1400 (@Cash.Proof.ajs ℝ q6 q1304 q1381) q1401
   let q1404 := Cash.Proof.pre (Cash.L.Lg q282) 1 Cash.Proof.eps
   have q1405 := @Cash.Proof.aLeaf ℝ q6 q1404 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1406 := @Cash.Proof.cLeaf ℝ q6 q1404 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1407 := Cash.Proof.pre (Cash.L.Lg q280) 1 Cash.Proof.eps
   let q1408 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1407
   have q1409 := Cash.Proof.left1 _ _ _ _ _ q1406 (@Cash.Proof.azr ℝ q6 q1408)
   have q1410 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q282) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q280) q344 q1405 q1409
   have q1411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨819201228791808, 0, 0⟩) (⟨819201228791808, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1407) (@Eq.refl Bool true)
   have q1412 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨819201228791808, 0, 0⟩) (⟨0, 1638402457583616, 0⟩) (@Cash.Proof.epsR ℝ q6 q1404) (@Eq.refl Bool true)
   let q1413 := Cash.Proof.leaf ⟨819201228791808, 0, 0⟩ q1407
   let q1414 := Cash.Proof.leaf ⟨0, 1638402457583616, 0⟩ q1404
   have q1415 := Cash.Proof.mulL _ _ _ _ _ _ q1411 q1412 (@Cash.Proof.aj ℝ q6 q1413 q1414)
   have q1416 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q1410)) q1415
   have q1417 := @Cash.Proof.aLeaf ℝ q6 q913 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1418 := @Cash.Proof.cLeaf ℝ q6 q913 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1419 := Cash.Proof.pre (Cash.L.Lg q25) 1 Cash.Proof.eps
   let q1420 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1419
   have q1421 := Cash.Proof.left0 _ _ _ _ _ q1418 (@Cash.Proof.azl ℝ q6 q1420)
   have q1422 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q27) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q25) q181 q1417 q1421
   have q1423 := @Cash.Proof.cLeaf ℝ q6 q1419 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1424 := Cash.Proof.both _ _ _ _ _ _ _ q1418 q1423 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1425 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q913) rfl
   have q1426 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1419) rfl
   have q1427 := Cash.Proof.mulL _ _ _ _ _ _ q1425 q1426 (@Cash.Proof.aj ℝ _ q914 _)
   have q1428 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1427 (Cash.L.negD _ _ 4 q1424 (Cash.L.packD _ _ q1422))
   have q1429 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q914 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1419)) Cash.Proof.Kind.eq q1428
   have q1430 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 32, 0⟩) (⟨0, 32, 0⟩) (@Cash.Proof.epsR ℝ q6 q913) rfl
   have q1431 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 32, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1419) rfl
   have q1432 := Cash.Proof.mulL _ _ _ _ _ _ q1430 q1431 (@Cash.Proof.aj ℝ _ _ _)
   have q1433 := @Cash.Proof.aLeaf ℝ q6 q1351 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1434 := @Cash.Proof.cLeaf ℝ q6 q1351 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1435 := Cash.Proof.pre (Cash.L.Lg q43) 1 Cash.Proof.eps
   let q1436 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1435
   have q1437 := Cash.Proof.left0 _ _ _ _ _ q1434 (@Cash.Proof.azl ℝ q6 q1436)
   have q1438 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q45) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q43) q159 q1433 q1437
   have q1439 := @Cash.Proof.cLeaf ℝ q6 q1435 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1440 := Cash.Proof.both _ _ _ _ _ _ _ q1434 q1439 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1441 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1351) rfl
   have q1442 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1435) rfl
   let q1443 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1435
   have q1444 := Cash.Proof.mulL _ _ _ _ _ _ q1441 q1442 (@Cash.Proof.aj ℝ q6 q1352 q1443)
   have q1445 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1444 (Cash.L.negD _ _ 4 q1440 (Cash.L.packD _ _ q1438))
   have q1446 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1352 q1443) Cash.Proof.Kind.eq q1445
   have q1447 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2048, 0⟩) (⟨0, 2048, 0⟩) (@Cash.Proof.epsR ℝ q6 q1351) rfl
   have q1448 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 2048, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1435) rfl
   let q1449 := Cash.Proof.leaf ⟨0, 2048, 0⟩ q1351
   let q1450 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1435
   have q1451 := Cash.Proof.mulL _ _ _ _ _ _ q1447 q1448 (@Cash.Proof.aj ℝ q6 q1449 q1450)
   let q1453 := q50⁻¹
   let q1454 := Cash.Proof.pre (Real.log q1453) 1 Cash.Proof.eps
   let q1455 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1454
   let q1456 := Cash.Proof.pre q394 10000 Cash.Proof.eps
   let q1457 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1456
   let q1458 := Cash.Proof.pre (Cash.L.Lg q1457) 1 Cash.Proof.eps
   let q1459 := Cash.Proof.node q1455 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1458)
   let q1462 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 5000 Cash.Proof.eps)
   let q1467 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 624 Cash.Proof.eps)
   let q1469 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 312 Cash.Proof.eps)
   let q1474 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 38 Cash.Proof.eps)
   let q1476 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 19 Cash.Proof.eps)
   let q1478 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre q394 18 Cash.Proof.eps)
   have q1479 := Cash.Proof.preB q394 _ _ _ 9 9 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1480 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1479 rfl
   have q1482 := fun (q1477 : Cash.L.D q1478 6) => Cash.L.Product.conflict _ _ _ q1480 _ _ _ (Cash.L.refute _ _ q848) (Cash.L.refute _ _ q848) q1477 (@Eq.refl Bool true)
   have q1483 := Cash.Proof.preB q394 _ _ _ 18 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1484 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1483 rfl
   have q1486 := fun (q1475 : Cash.L.D q1476 6) => Cash.L.Product.conflict _ _ _ q1484 _ _ _ (Cash.L.refute _ _ q1482) (Cash.L.refute _ _ q836) q1475 (@Eq.refl Bool true)
   have q1487 := Cash.Proof.preB q394 _ _ _ 19 19 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1488 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1487 rfl
   have q1490 := fun (q1473 : Cash.L.D q1474 6) => Cash.L.Product.conflict _ _ _ q1488 _ _ _ (Cash.L.refute _ _ q1486) (Cash.L.refute _ _ q1486) q1473 (@Eq.refl Bool true)
   have q1491 := Cash.Proof.preB q394 _ _ _ 38 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1492 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1491 rfl
   have q1494 := fun (q1472 : Cash.L.D q454 6) => Cash.L.Product.conflict _ _ _ q1492 _ _ _ (Cash.L.refute _ _ q1490) (Cash.L.refute _ _ q836) q1472 (@Eq.refl Bool true)
   have q1496 := fun (q1471 : Cash.L.D q455 6) => Cash.L.Product.conflict _ _ _ q457 _ _ _ (Cash.L.refute _ _ q1494) (Cash.L.refute _ _ q1494) q1471 rfl
   have q1498 := fun (q1470 : Cash.L.D q506 6) => Cash.L.Product.conflict _ _ _ q508 _ _ _ (Cash.L.refute _ _ q1496) (Cash.L.refute _ _ q1496) q1470 rfl
   have q1499 := Cash.Proof.preB q394 _ _ _ 156 156 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1500 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1499 rfl
   have q1502 := fun (q1468 : Cash.L.D q1469 6) => Cash.L.Product.conflict _ _ _ q1500 _ _ _ (Cash.L.refute _ _ q1498) (Cash.L.refute _ _ q1498) q1468 (@Eq.refl Bool true)
   have q1503 := Cash.Proof.preB q394 _ _ _ 312 312 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1504 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1503 rfl
   have q1506 := fun (q1466 : Cash.L.D q1467 6) => Cash.L.Product.conflict _ _ _ q1504 _ _ _ (Cash.L.refute _ _ q1502) (Cash.L.refute _ _ q1502) q1466 (@Eq.refl Bool true)
   have q1507 := Cash.Proof.preB q394 _ _ _ 624 1 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1508 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1507 rfl
   have q1510 := fun (q1465 : Cash.L.D q930 6) => Cash.L.Product.conflict _ _ _ q1508 _ _ _ (Cash.L.refute _ _ q1506) (Cash.L.refute _ _ q836) q1465 (@Eq.refl Bool true)
   have q1512 := fun (q1464 : Cash.L.D q395 6) => Cash.L.Product.conflict _ _ _ q932 _ _ _ (Cash.L.refute _ _ q1510) (Cash.L.refute _ _ q1510) q1464 rfl
   have q1514 := fun (q1463 : Cash.L.D q396 6) => Cash.L.Product.conflict _ _ _ q398 _ _ _ (Cash.L.refute _ _ q1512) (Cash.L.refute _ _ q1512) q1463 rfl
   have q1515 := Cash.Proof.preB q394 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1516 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1515 rfl
   have q1518 := fun (q1461 : Cash.L.D q1462 6) => Cash.L.Product.conflict _ _ _ q1516 _ _ _ (Cash.L.refute _ _ q1514) (Cash.L.refute _ _ q1514) q1461 (@Eq.refl Bool true)
   have q1519 := Cash.Proof.preB q394 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1520 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1519 rfl
   have q1522 := fun (q1460 : Cash.L.D q1457 6) => Cash.L.Product.conflict _ _ _ q1520 _ _ _ (Cash.L.refute _ _ q1518) (Cash.L.refute _ _ q1518) q1460 (@Eq.refl Bool true)
   have q1523 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q394)
   have q1524 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1523 q654) q840
   have q1525 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1524 q844) (@Cash.Proof.normAtom ℝ q6 q394) q722
   have q1526 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1525 q1480) (@Cash.Proof.normAtom ℝ q6 q394) q1484
   have q1527 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1526 q1488) (@Cash.Proof.normAtom ℝ q6 q394) q1492
   have q1528 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1527 q457) q508
   have q1529 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1528 q1500) q1504
   have q1530 := Cash.Proof.powSucc _ _ _ _ _ q1529 (@Cash.Proof.normAtom ℝ q6 q394) q1508
   have q1531 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1530 q932) q398
   have q1532 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1531 q1516) q1520
   have q1533 := @Cash.Proof.cLeaf ℝ q6 q1456 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1534 := @Cash.Proof.normNeg ℝ _ (q394 ^ 10000) q1457 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1456) q1532 q1533
   have q1535 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q1453) q1534 (@Cash.Proof.ajs ℝ _ _ _)
   have q1536 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1535 (And.left (And.right q56))
   have q1537 := @Cash.Proof.cLeaf ℝ q6 q1456 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1538 := Cash.Proof.pre q1453 1 Cash.Proof.eps
   have q1539 := @Cash.Proof.cLeaf ℝ q6 q1538 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1540 := Cash.Proof.both _ _ _ _ _ _ _ q1537 q1539 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1541 := Cash.L.linkGiven _ _ _ (@Cash.Proof.normAtom ℝ q6 q1453) (@Cash.Proof.normAtom ℝ _ _)
   have q1542 := @Cash.Proof.cLeaf ℝ q6 q1538 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1543 := @Cash.Proof.left1 ℝ _ q1457 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1538) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1538) Cash.Proof.z q1457 q1542 (@Cash.Proof.azr ℝ q6 q1457)
   have q1544 := @Cash.Proof.cLeaf ℝ q6 q1454 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1545 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1458
   have q1546 := Cash.Proof.left0 _ _ _ _ _ q1544 (@Cash.Proof.azl ℝ q6 q1545)
   have q1547 := @Cash.L.topD ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1538)
   have q1548 := @Cash.Proof.cLeaf ℝ q6 q1454 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1549 := @Cash.Proof.cLeaf ℝ q6 q1458 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1550 := @Cash.Proof.both ℝ _ q1455 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1458) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1454) q1545 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1548 q1549 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1552 := fun (q1452 : Cash.L.D q1459 2) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1457) q1541 q1543 q1546 _ _ 6 1 (Cash.L.refute _ _ q1522) q1547 (Cash.L.negD _ _ 5 q1540
     (Cash.L.packD _ _ q1536)) (Cash.L.negD _ _ _ q1550 q1452) (@Eq.refl Bool true)
   have q1553 := @Cash.L.unpackD ℝ q6 q1459 Cash.Proof.Kind.ge (Cash.L.refute _ _ q1552)
   have q1554 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1454) (@Eq.refl Bool true)
   have q1555 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1458) (@Eq.refl Bool true)
   let q1556 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q1454
   let q1557 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q1458
   have q1558 := Cash.Proof.mulL _ _ _ _ _ _ q1554 q1555 (@Cash.Proof.aj ℝ q6 q1556 q1557)
   have q1559 := Cash.Proof.hmul _ _ _ _ _ q1553 (@Cash.Proof.hpos ℝ q6 (⟨10000, 0, 0⟩) rfl) q1558
   have q1560 := Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1446 q1451) q1559 (@Cash.Proof.both ℝ _ q1449 q1450 q1556 q1557 _ _ _ (@Cash.Proof.aj ℝ _ q1449 q1556) (@Cash.Proof.ajs ℝ _ q1450 q1557)
     (@Cash.Proof.aj ℝ _ _ _))
   let q1562 := Cash.Proof.pre (Cash.L.Lg q37) 1 Cash.Proof.eps
   let q1563 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1562
   let q1564 := Cash.Proof.pre (Cash.L.Lg q49) 1 Cash.Proof.eps
   let q1565 := Cash.Proof.leaf ⟨0, 1, 0⟩ q1564
   let q1566 := Cash.Proof.pre (Cash.L.Lg q39) 1 Cash.Proof.eps
   let q1567 := Cash.Proof.node q1563 (Cash.Proof.node q1565 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1566))
   let q1568 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1566
   let q1569 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1564
   have q1570 := @Cash.Proof.cLeaf ℝ q6 q1564 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1571 := @Cash.Proof.cLeaf ℝ q6 q1566 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1572 := Cash.Proof.both _ _ _ _ _ _ _ q1570 q1571 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1573 := Cash.Proof.left1 _ _ _ _ _ q1572 (@Cash.Proof.azr ℝ q6 q1563)
   have q1574 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q39) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) q166
     (@Cash.Proof.ajs ℝ q6 q1568 q1569) q1573
   have q1578 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨512, 0, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1562) (@Eq.refl Bool true)
   have q1579 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q1580 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q1566) rfl
   have q1581 := Cash.Proof.mulL _ _ _ _ _ _ q1579 q1580 (@Cash.Proof.aj ℝ _ _ _)
   let q1582 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1562
   let q1583 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1564
   let q1584 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1566
   have q1585 := @Cash.Proof.aj ℝ q6 q1582 (Cash.Proof.node q1583 q1584)
   let q1588 := Cash.Proof.leaf ⟨16, 0, 0⟩ q1419
   let q1589 := Cash.Proof.node q1556 q1582
   let q1590 := Cash.Proof.node q1588 q1589
   have q1591 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1588 q1589) (@Cash.Proof.aj ℝ q6 q1449 q1590)
   let q1592 := Cash.Proof.leaf ⟨0, 32, 0⟩ q913
   let q1593 := Cash.Proof.node q1449 q1590
   have q1594 := Cash.Proof.left1 _ _ _ _ _ q1591 (@Cash.Proof.aj ℝ q6 q1592 q1593)
   let q1595 := Cash.Proof.node q1450 q1584
   have q1596 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1592 q1593) (Cash.Proof.node (Cash.Proof.node q1583 q1557) q1595)
   have q1598 := @Cash.Proof.aLeaf ℝ q6 q1310 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1599 := Cash.Proof.preB q243 _ _ _ 3125 3125 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1600 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1599 rfl
   have q1601 := @Cash.Proof.cLeaf ℝ q6 q1310 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1602 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1203)
   have q1603 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1309) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1199) q1600 q1598 (Cash.Proof.left0 _ _ _ _ _ q1601 q1602)
   have q1604 := @Cash.Proof.cLeaf ℝ q6 q1203 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1605 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1310) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1203) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1310) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1203) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1601 q1604
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1606 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1310) rfl
   have q1607 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1203) rfl
   let q1608 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1203
   have q1609 := Cash.Proof.mulL _ _ _ _ _ _ q1606 q1607 (@Cash.Proof.aj ℝ q6 q1315 q1608)
   have q1610 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1609 (Cash.L.negD _ _ 4 q1605 (Cash.L.packD _ _ q1603))
   have q1611 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1315 q1608) Cash.Proof.Kind.eq q1610
   have q1612 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200004799968, 0⟩) (⟨0, 3200004799968, 0⟩) (@Cash.Proof.epsR ℝ q6 q1310) rfl
   have q1613 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3200004799968, 0⟩) (⟨1600002399984, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1203) rfl
   let q1614 := Cash.Proof.leaf ⟨0, 3200004799968, 0⟩ q1310
   let q1615 := Cash.Proof.leaf ⟨1600002399984, 0, 0⟩ q1203
   have q1616 := Cash.Proof.mulL _ _ _ _ _ _ q1612 q1613 (@Cash.Proof.aj ℝ q6 q1614 q1615)
   let q1618 := Cash.Proof.leaf ⟨1, 0, 0⟩ q861
   let q1619 := Cash.Proof.pre (Cash.L.Lg q35) 1 Cash.Proof.eps
   let q1620 := Cash.Proof.node q1618 (Cash.Proof.node q1565 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1619))
   let q1621 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1619
   have q1622 := @Cash.Proof.cLeaf ℝ q6 q1619 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1623 := Cash.Proof.both _ _ _ _ _ _ _ q1570 q1622 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1624 := Cash.Proof.left1 _ _ _ _ _ q1623 (@Cash.Proof.azr ℝ q6 q1618)
   have q1625 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q35) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q33) q171
     (@Cash.Proof.ajs ℝ q6 q1621 q1569) q1624
   have q1629 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨256, 0, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q861) rfl
   have q1630 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q1631 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨256, 0, 0⟩) (⟨0, 256, 0⟩) (@Cash.Proof.epsR ℝ q6 q1619) rfl
   have q1632 := Cash.Proof.mulL _ _ _ _ _ _ q1630 q1631 (@Cash.Proof.aj ℝ _ _ _)
   let q1633 := Cash.Proof.leaf ⟨256, 0, 0⟩ q861
   let q1634 := Cash.Proof.leaf ⟨0, 256, 0⟩ q1619
   have q1635 := @Cash.Proof.aj ℝ q6 q1633 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 256, 0⟩ q1564) q1634)
   let q1638 := Cash.Proof.node q1615 q1633
   let q1639 := Cash.Proof.node q1614 q1449
   let q1640 := Cash.Proof.node q1590 q1638
   have q1641 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1449 q1614) (@Cash.Proof.aj ℝ q6 q1590 q1638) (@Cash.Proof.aj ℝ q6 q1639 q1640)
   let q1642 := Cash.Proof.node q1639 q1640
   have q1643 := Cash.Proof.left1 _ _ _ _ _ q1641 (@Cash.Proof.aj ℝ q6 q1592 q1642)
   have q1644 := @Cash.Proof.aLeaf ℝ q6 q1564 (⟨0, 512, 0⟩) (⟨0, 256, 0⟩) (⟨0, 768, 0⟩) rfl
   let q1645 := Cash.Proof.leaf ⟨0, 768, 0⟩ q1564
   have q1646 := Cash.Proof.left0 _ _ _ _ _ q1644 (@Cash.Proof.aj ℝ q6 q1645 q1557)
   let q1647 := Cash.Proof.node q1645 q1557
   let q1648 := Cash.Proof.node q1595 q1634
   have q1649 := Cash.Proof.both _ _ _ _ _ _ _ q1646 (@Cash.Proof.aj ℝ q6 q1595 q1634) (@Cash.Proof.aj ℝ q6 q1647 q1648)
   have q1650 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1592 q1642) (Cash.Proof.node q1647 q1648)
   let q1652 := Cash.Proof.node q1413 q1640
   have q1653 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1413 q1640) (@Cash.Proof.aj ℝ q6 q1639 q1652)
   let q1654 := Cash.Proof.node q1639 q1652
   have q1655 := Cash.Proof.right1 _ _ _ _ _ q1653 (@Cash.Proof.aj ℝ q6 q1592 q1654)
   let q1656 := Cash.Proof.node q1645 q1414
   have q1657 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1414 q1645) (@Cash.Proof.aj ℝ q6 q1656 q1557)
   let q1658 := Cash.Proof.node q1656 q1557
   have q1659 := Cash.Proof.right0 _ _ _ _ _ q1657 (@Cash.Proof.aj ℝ q6 q1658 q1648)
   have q1660 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1592 q1654) (Cash.Proof.node q1658 q1648)
   have q1662 := @Cash.Proof.aLeaf ℝ q6 q1206 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1663 := Cash.Proof.preB q243 _ _ _ 12500 12500 (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps)
   have q1664 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q1663 rfl
   have q1665 := @Cash.Proof.cLeaf ℝ q6 q1206 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1666 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q704)
   have q1667 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1200) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q701) q1664 q1662 (Cash.Proof.left0 _ _ _ _ _ q1665 q1666)
   have q1668 := @Cash.Proof.cLeaf ℝ q6 q704 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1669 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1206) (Cash.Proof.leaf ⟨1, 0, 0⟩ q704) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1206) (Cash.Proof.leaf ⟨0, 1, 0⟩ q704) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1665 q1668
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1670 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1206) rfl
   have q1671 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q704) rfl
   let q1672 := Cash.Proof.leaf ⟨0, 1, 1⟩ q704
   have q1673 := Cash.Proof.mulL _ _ _ _ _ _ q1670 q1671 (@Cash.Proof.aj ℝ q6 q1207 q1672)
   have q1674 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1673 (Cash.L.negD _ _ 4 q1669 (Cash.L.packD _ _ q1667))
   have q1675 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1207 q1672) Cash.Proof.Kind.eq q1674
   have q1676 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800001199992, 0⟩) (⟨0, 800001199992, 0⟩) (@Cash.Proof.epsR ℝ q6 q1206) rfl
   have q1677 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 800001199992, 0⟩) (⟨400000599996, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q704) rfl
   let q1678 := Cash.Proof.leaf ⟨0, 800001199992, 0⟩ q1206
   let q1679 := Cash.Proof.leaf ⟨400000599996, 0, 0⟩ q704
   have q1680 := Cash.Proof.mulL _ _ _ _ _ _ q1676 q1677 (@Cash.Proof.aj ℝ q6 q1678 q1679)
   have q1681 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q1682 := Cash.Proof.mLeaf _ _ _ (⟨248776, 0, 0⟩) (⟨1, 0, 0⟩) (⟨248776, 0, 0⟩) q1681 rfl
   have q1683 := @Cash.Proof.epsL ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)
   have q1684 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 0⟩) (⟨17857, 0, 0⟩) q1683 (@Eq.refl Bool true)
   have q1685 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 248776, 0⟩) (⟨248776, 0, 0⟩) rfl
   have q1686 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨17857, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1687 := Cash.L.numCmp _ _ _ _ _ _ _ _ _ q214 q297 (@Cash.Proof.hpos ℝ q6 (⟨2, 0, 0⟩) rfl) (@Cash.Proof.hpos ℝ q6 (⟨15625, 0, 0⟩) rfl) q1682 q1684 (Cash.Proof.left1 _ _ _ _ _ q1685 q1686) (@Eq.refl Bool true)
   have q1688 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 0⟩) (⟨1, 0, 17856⟩) (⟨0, 248776, 17856⟩) q219 rfl
   have q1689 := Cash.Proof.mLeaf _ _ _ (⟨17857, 0, 0⟩) (⟨1, 0, 17856⟩) (⟨1, 0, 0⟩) q1193 rfl
   have q1690 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1691 := Cash.L.posScaleD _ _ _ 1 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 17856⟩) rfl) (Cash.Proof.mulL _ _ _ _ _ _ q1689 q1688 q1690) (Cash.L.packD _ _ q1687)
   have q1692 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 248776, 17856⟩ (Cash.Proof.pre (Cash.L.Lg
     (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt q1691
   have q1693 := Cash.Proof.mLeaf _ _ _ (⟨0, 248776, 17856⟩) (⟨10000014999900000, 0, 0⟩) (⟨0, 2487763731615122400000, 17856⟩) q219 rfl
   have q1694 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000014999900000, 0, 0⟩) (⟨10000014999900000, 0, 0⟩) q1193 rfl
   have q1695 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨10000014999900000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩
     (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1696 := Cash.Proof.hmul _ _ _ _ _ q1692 q1190 (Cash.Proof.mulL _ _ _ _ _ _ q1694 q1693 q1695)
   have q1697 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q1675 q1680) q1696 (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ q1678 q1679 _ _ _ (@Cash.Proof.aj ℝ _ q1679 _) (@Cash.Proof.aj ℝ _ q1678 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q1699 := Cash.Proof.left1 _ _ _ _ _ q209 (@Cash.Proof.azr ℝ q6 q573)
   have q1706 := fun (q1704 : Cash.L.D q1199 6) => Cash.L.Product.conflict _ _ _ q1600 _ _ _ (Cash.L.refute _ _ q1329) (Cash.L.refute _ _ q1329) q1704 rfl
   have q1708 := fun (q1703 : Cash.L.D q1200 6) => Cash.L.Product.conflict _ _ _ q1202 _ _ _ (Cash.L.refute _ _ q1706) (Cash.L.refute _ _ q1706) q1703 rfl
   have q1710 := fun (q1702 : Cash.L.D q701 6) => Cash.L.Product.conflict _ _ _ q1664 _ _ _ (Cash.L.refute _ _ q1708) (Cash.L.refute _ _ q1708) q1702 rfl
   have q1712 := fun (q1701 : Cash.L.D q564 6) => Cash.L.Product.conflict _ _ _ q703 _ _ _ (Cash.L.refute _ _ q1710) (Cash.L.refute _ _ q1710) q1701 rfl
   have q1714 := fun (q1700 : Cash.L.D q566 6) => Cash.L.Product.conflict _ _ _ q568 _ _ _ (Cash.L.refute _ _ q1712) (Cash.L.refute _ _ q1712) q1700 rfl
   have q1715 := Cash.Proof.normPowOne _ _ (@Cash.Proof.normAtom ℝ q6 q243)
   have q1716 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1715 q332) (@Cash.Proof.normAtom ℝ q6 q243) q336
   have q1717 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1716 q340) q344
   have q1718 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1717 q348) q352
   have q1719 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1718 q356) (@Cash.Proof.normAtom ℝ q6 q243) q360
   have q1720 := Cash.Proof.powSucc _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1719 q364) (@Cash.Proof.normAtom ℝ q6 q243) q368
   have q1721 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1720 q372) q376
   have q1722 := Cash.Proof.powSucc _ _ _ _ _ q1721 (@Cash.Proof.normAtom ℝ q6 q243) q255
   have q1723 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1722 q1323) q1039
   have q1724 := Cash.Proof.powSucc _ _ _ _ _ q1723 (@Cash.Proof.normAtom ℝ q6 q243) q1313
   have q1725 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1724 q1600) q1202
   have q1726 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ q1725 q1664) q703
   have q1727 := @Cash.Proof.cLeaf ℝ q6 q565 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1728 := @Cash.Proof.normNeg ℝ _ (q243 ^ 100000) q566 (Cash.Proof.leaf ⟨0, 1, 0⟩ q565) (Cash.Proof.powDouble _ _ _ _ q1726 q568) q1727
   have q1729 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ q6 q12) q1728 (@Cash.Proof.ajs ℝ _ q602 _)
   have q1730 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ q1729 (And.left (And.right (And.right (Dial.geo q2))))
   have q1731 := @Cash.Proof.cLeaf ℝ q6 q565 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1732 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q565) q602 q566 (Cash.Proof.leaf ⟨0, 1, 0⟩ q203) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1731 q204 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1733 := @Cash.Proof.cLeaf ℝ q6 q203 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1734 := @Cash.Proof.left1 ℝ _ q566 (Cash.Proof.leaf ⟨0, 1, 0⟩ q203) q602 Cash.Proof.z q566 q1733 (@Cash.Proof.azr ℝ q6 q566)
   have q1736 := fun (q1698 : Cash.L.D (Cash.Proof.node q573 q14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q566) q483 q1734 q1699 _ _ 6 _ (Cash.L.refute _ _ q1714) (@Cash.L.topD ℝ q6 q602)
     (Cash.L.negD _ _ 5 q1732 (Cash.L.packD _ _ q1730)) q1698 (@Eq.refl Bool true)
   have q1737 := @Cash.Proof.cLeaf ℝ q6 q572 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1738 := Cash.Proof.both _ _ _ _ _ _ _ q1737 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1739 := Cash.L.negD _ _ _ q1738 (Cash.L.refute _ _ q1736)
   have q1740 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q572) q211) Cash.Proof.Kind.ge q1739
   have q1741 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000149999, 0, 0⟩) (⟨0, 100000149999, 0⟩) (@Cash.Proof.epsR ℝ q6 q572) rfl
   have q1742 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000149999, 0, 0⟩) (⟨100000149999, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q1743 := Cash.Proof.mulL _ _ _ _ _ _ q1741 q1742 (@Cash.Proof.aj ℝ _ _ _)
   have q1744 := Cash.Proof.hmul _ _ _ _ _ q1740 (@Cash.Proof.hpos ℝ q6 (⟨100000149999, 0, 0⟩) rfl) q1743
   let q1745 := Cash.Proof.node q1679 (Cash.Proof.leaf ⟨10000014999900000, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q1746 := Cash.Proof.leaf ⟨100000149999, 0, 0⟩ q13
   let q1747 := Cash.Proof.node q1745 q1746
   have q1748 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1745 q1746) (@Cash.Proof.aj ℝ q6 q1678 q1747)
   let q1749 := Cash.Proof.leaf ⟨0, 100000149999, 0⟩ q572
   let q1750 := Cash.Proof.node q1678 q1747
   have q1751 := Cash.Proof.right1 _ _ _ _ _ q1748 (@Cash.Proof.aj ℝ q6 q1749 q1750)
   have q1752 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1749 q1750) (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1753 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1697 q1744 (Cash.Proof.left0 _ _ _ _ _ q1751 q1752)
   let q1755 := Cash.Proof.pre (Cash.L.Lg q41) 1 Cash.Proof.eps
   let q1756 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1755
   let q1757 := Cash.Proof.node q1756 (Cash.Proof.node q1565 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1435))
   have q1758 := @Cash.Proof.cLeaf ℝ q6 q1435 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1759 := Cash.Proof.both _ _ _ _ _ _ _ q1570 q1758 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1760 := Cash.Proof.left1 _ _ _ _ _ q1759 (@Cash.Proof.azr ℝ q6 q1756)
   have q1761 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q43) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q41) q161
     (@Cash.Proof.ajs ℝ q6 q1436 q1569) q1760
   have q1765 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1024, 0, 0⟩) (⟨1024, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1755) (@Eq.refl Bool true)
   have q1766 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q1767 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q1435) rfl
   have q1768 := Cash.Proof.mulL _ _ _ _ _ _ q1766 q1767 (@Cash.Proof.aj ℝ _ _ _)
   let q1769 := Cash.Proof.leaf ⟨1024, 0, 0⟩ q1755
   let q1770 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1564
   let q1771 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1435
   have q1772 := @Cash.Proof.aj ℝ q6 q1769 (Cash.Proof.node q1770 q1771)
   let q1775 := Cash.Proof.pre (Cash.L.Lg q754) 1 Cash.Proof.eps
   let q1776 := Cash.Proof.pre (Cash.L.Lg q756) 1 Cash.Proof.eps
   let q1777 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1776
   let q1778 := Cash.Proof.node (Cash.Proof.node q211 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1775)) q1777
   have q1779 := @Cash.Proof.cLeaf ℝ q6 q1776 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1780 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1775
   have q1781 := Cash.Proof.left0 _ _ _ _ _ q209 (@Cash.Proof.azl ℝ q6 q1780)
   have q1782 := Cash.Proof.both _ _ _ _ _ _ _ q1781 q1779 (@Cash.Proof.azr ℝ q6 q1780)
   have q1783 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q756) q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q754) q762 (@Cash.Proof.ajs ℝ q6 q1777 q211) q1782
   have q1784 := @Cash.L.weaken ℝ _ q754 1 3 rfl (Cash.L.refute _ _ q764)
   have q1785 := @Cash.Proof.cLeaf ℝ q6 q1776 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1786 := @Cash.Proof.cLeaf ℝ q6 q1775 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1787 := Cash.Proof.both _ _ _ _ _ _ _ q543 q1786 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1788 := Cash.Proof.both _ _ _ _ _ _ _ q1787 q1785 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1790 := fun (q1774 : Cash.L.D q1778 3) => Cash.L.orClash _ _ _ _ q1783 q1784 (Cash.L.negD _ _ _ q1788 q1774)
   have q1791 := @Cash.L.unpackD ℝ q6 q1778 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1790)
   have q1792 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1776) rfl
   have q1793 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q1794 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 6400000000, 0⟩) (⟨6400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1775) rfl
   have q1795 := Cash.Proof.mulL _ _ _ _ _ _ q1793 q1794 (@Cash.Proof.aj ℝ _ _ _)
   let q1796 := Cash.Proof.leaf ⟨6400000000, 0, 0⟩ q1775
   let q1797 := Cash.Proof.leaf ⟨0, 6400000000, 0⟩ q1776
   have q1798 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 6400000000, 0⟩ q13) q1796) q1797
   have q1799 := Cash.Proof.heqMul _ _ _ q1791 (Cash.Proof.mulL _ _ _ _ _ _ q1795 q1792 q1798)
   have q1801 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨100000149999, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨93600149999, 0, 0⟩) rfl
   let q1802 := Cash.Proof.leaf ⟨93600149999, 0, 0⟩ q13
   have q1803 := Cash.Proof.left1 _ _ _ _ _ q1801 (@Cash.Proof.aj ℝ q6 q1745 q1802)
   let q1804 := Cash.Proof.node q1745 q1802
   let q1805 := Cash.Proof.node q1769 q1796
   have q1806 := Cash.Proof.right0 _ _ _ _ _ q1803 (@Cash.Proof.aj ℝ q6 q1804 q1805)
   let q1807 := Cash.Proof.node q1804 q1805
   have q1808 := Cash.Proof.left1 _ _ _ _ _ q1806 (@Cash.Proof.aj ℝ q6 q1678 q1807)
   let q1809 := Cash.Proof.node q1678 q1807
   have q1810 := Cash.Proof.left1 _ _ _ _ _ q1808 (@Cash.Proof.aj ℝ q6 q1749 q1809)
   have q1811 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1771
   let q1812 := Cash.Proof.node q1770 q1797
   let q1813 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1771
   have q1814 := Cash.Proof.right1 _ _ _ _ _ q1811 (@Cash.Proof.aj ℝ q6 q1812 q1813)
   have q1815 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1749 q1809) (Cash.Proof.node q1812 q1813)
   have q1817 := @Cash.Proof.cLeaf ℝ q6 q1435 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q1818 := @Cash.Proof.left0 ℝ _ q1450 q1584 q1771 Cash.Proof.z q1584 q1817 (@Cash.Proof.azl ℝ q6 q1584)
   have q1819 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1584
   let q1820 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 2487763731615122400000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q1584
   have q1821 := Cash.Proof.left0 _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1818 q1819) (@Cash.Proof.aj ℝ q6 q1820 q1634)
   have q1822 := @Cash.Proof.aLeaf ℝ q6 q1564 (⟨0, 768, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1792, 0⟩) rfl
   let q1823 := Cash.Proof.leaf ⟨0, 1792, 0⟩ q1564
   let q1824 := Cash.Proof.node q1797 q1414
   have q1825 := Cash.Proof.both _ _ _ _ _ _ _ q1822 (@Cash.Proof.ajs ℝ q6 q1414 q1797) (@Cash.Proof.aj ℝ q6 q1823 q1824)
   let q1826 := Cash.Proof.node q1823 q1824
   have q1827 := Cash.Proof.left0 _ _ _ _ _ q1825 (@Cash.Proof.aj ℝ q6 q1826 q1557)
   let q1828 := Cash.Proof.node q1826 q1557
   let q1829 := Cash.Proof.node q1820 q1634
   have q1830 := Cash.Proof.both _ _ _ _ _ _ _ q1827 q1821 (@Cash.Proof.aj ℝ q6 q1828 q1829)
   let q1831 := Cash.Proof.node q1678 q1639
   let q1832 := Cash.Proof.node q1652 q1807
   have q1833 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1639 q1678) (@Cash.Proof.aj ℝ q6 q1652 q1807) (@Cash.Proof.aj ℝ q6 q1831 q1832)
   let q1834 := Cash.Proof.node q1749 q1592
   let q1835 := Cash.Proof.node q1831 q1832
   have q1836 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1592 q1749) q1833 (@Cash.Proof.aj ℝ q6 q1834 q1835)
   have q1837 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1834 q1835) (Cash.Proof.node q1828 q1829)
   have q1839 := @Cash.Proof.cLeaf ℝ q6 q1206 (⟨800001199992, 0, 0⟩) (⟨0, 800001199992, 0⟩) rfl
   have q1840 := @Cash.Proof.left0 ℝ _ q1212 q1243 q1678 Cash.Proof.z q1243 q1839 (@Cash.Proof.azl ℝ q6 q1243)
   let q1841 := Cash.Proof.node q1386 q1243
   have q1842 := @Cash.Proof.left1 ℝ _ q1386 q1279 q1678 q1243 q1841 q1840 (@Cash.Proof.aj ℝ q6 q1386 q1243)
   have q1843 := Cash.Proof.left0 _ _ _ _ _ q1842 (@Cash.Proof.aj ℝ q6 q1841 q1281)
   let q1844 := Cash.Proof.node q1841 q1281
   have q1845 := Cash.Proof.left1 _ _ _ _ _ q1843 (@Cash.Proof.aj ℝ q6 q1296 q1844)
   have q1846 := @Cash.Proof.cLeaf ℝ q6 q1310 (⟨3200004799968, 0, 0⟩) (⟨0, 3200004799968, 0⟩) rfl
   have q1847 := @Cash.Proof.cLeaf ℝ q6 q1351 (⟨2048, 0, 0⟩) (⟨0, 2048, 0⟩) rfl
   have q1848 := @Cash.Proof.both ℝ _ q1345 q1357 q1614 q1449 Cash.Proof.z Cash.Proof.z Cash.Proof.z q1846 q1847 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1849 := @Cash.Proof.left0 ℝ _ q1361 q1375 q1639 Cash.Proof.z q1375 q1848 (@Cash.Proof.azl ℝ q6 q1375)
   let q1850 := Cash.Proof.node q1296 q1844
   have q1851 := Cash.Proof.both _ _ _ _ _ _ _ q1845 q1849 (@Cash.Proof.aj ℝ q6 q1850 q1375)
   have q1852 := @Cash.Proof.cLeaf ℝ q6 q1203 (⟨0, 1600002399984, 0⟩) (⟨1600002399984, 0, 0⟩) rfl
   have q1853 := @Cash.Proof.right0 ℝ _ q1615 q1633 q1213 Cash.Proof.z q1633 q1852 (@Cash.Proof.azl ℝ q6 q1633)
   let q1854 := Cash.Proof.node q1244 q1556
   have q1855 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1244 q1556) (@Cash.Proof.aj ℝ q6 q1854 q1582)
   let q1856 := Cash.Proof.node q1854 q1582
   have q1857 := Cash.Proof.right1 _ _ _ _ _ q1855 (@Cash.Proof.aj ℝ q6 q1588 q1856)
   let q1858 := Cash.Proof.node q1588 q1856
   have q1859 := Cash.Proof.both _ _ _ _ _ _ _ q1857 q1853 (@Cash.Proof.aj ℝ q6 q1858 q1633)
   let q1860 := Cash.Proof.node q1858 q1633
   have q1861 := Cash.Proof.right1 _ _ _ _ _ q1859 (@Cash.Proof.aj ℝ q6 q1413 q1860)
   have q1862 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨15625, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 10000014999900000, 0⟩) (⟨10000014999900000, 0, 0⟩) rfl
   have q1863 := Cash.Proof.right1 _ _ _ _ _ q1862 (@Cash.Proof.azr ℝ q6 q1679)
   have q1864 := Cash.Proof.right0 _ _ _ _ _ q1863 (@Cash.Proof.aj ℝ q6 q1679 q1802)
   let q1865 := Cash.Proof.node q1679 q1802
   have q1866 := Cash.Proof.right0 _ _ _ _ _ q1864 (@Cash.Proof.aj ℝ q6 q1865 q1805)
   have q1867 := Cash.Proof.both _ _ _ _ _ _ _ q1861 q1866 (@Cash.Proof.aj ℝ _ _ _)
   have q1868 := Cash.Proof.both _ _ _ _ _ _ _ q1851 q1867 (@Cash.Proof.aj ℝ _ _ _)
   let q1869 := Cash.Proof.node q1592 q1275
   have q1870 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1275 q1592) (@Cash.Proof.aj ℝ q6 q1869 q1343)
   let q1871 := Cash.Proof.node q1749 q1257
   let q1872 := Cash.Proof.node q1869 q1343
   have q1873 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1257 q1749) q1870 (@Cash.Proof.aj ℝ q6 q1871 q1872)
   have q1874 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1871 q1872) (Cash.Proof.node (Cash.Proof.node q1850 q1375) (Cash.Proof.node (Cash.Proof.node q1413 q1860) (Cash.Proof.node q1865 q1805)))
   let q1875 := Cash.Proof.node q1358 q1797
   have q1876 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1358 q1797) (@Cash.Proof.aj ℝ q6 q1875 q1414)
   let q1877 := Cash.Proof.node q1875 q1414
   have q1878 := Cash.Proof.right1 _ _ _ _ _ q1876 (@Cash.Proof.aj ℝ q6 q1823 q1877)
   let q1879 := Cash.Proof.node q1823 q1877
   have q1880 := @Cash.Proof.aj ℝ q6 q1879 (Cash.Proof.node q1380 q1557)
   have q1881 := Cash.Proof.both _ _ _ _ _ _ _ q1878 (@Cash.Proof.aj ℝ q6 q1380 q1557) q1880
   have q1882 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 60000089999400000, 0⟩) (⟨0, 2487763731615122400000, 17856⟩) (⟨0, 3559185338734408200000, 17856⟩) rfl
   have q1883 := @Cash.Proof.aj ℝ q6 q1246 (Cash.Proof.leaf ⟨0, 3559185338734408200000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q1884 := Cash.Proof.node q1246 (Cash.Proof.leaf ⟨0, 3559185338734408200000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q1885 := Cash.Proof.right0 _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1882 q1883) (@Cash.Proof.aj ℝ q6 q1884 q1584)
   let q1886 := Cash.Proof.node q1634 q1182
   have q1887 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1182 q1634) (@Cash.Proof.aj ℝ q6 q1886 q1160)
   have q1888 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1884 q1584) (Cash.Proof.node q1886 q1160)
   have q1889 := Cash.Proof.both _ _ _ _ _ _ _ q1881 (Cash.Proof.both _ _ _ _ _ _ _ q1885 q1887 q1888) (@Cash.Proof.aj ℝ _ _ _)
   have q1890 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q1873 q1868 q1874) q1889 (@Cash.Proof.aj ℝ _ _ _)
   have q1892 := @Cash.Proof.cLeaf ℝ q6 q572 (⟨100000149999, 0, 0⟩) (⟨0, 100000149999, 0⟩) rfl
   have q1893 := @Cash.Proof.left0 ℝ _ q578 q638 q1749 Cash.Proof.z q638 q1892 (@Cash.Proof.azl ℝ q6 q638)
   let q1894 := Cash.Proof.node q638 q664
   have q1895 := @Cash.Proof.left0 ℝ _ q644 q664 q1749 q638 q1894 q1893 (@Cash.Proof.aj ℝ q6 q638 q664)
   have q1896 := Cash.Proof.right0 _ _ _ _ _ q1895 (@Cash.Proof.aj ℝ q6 q1894 q1257)
   let q1897 := Cash.Proof.node q1894 q1257
   have q1898 := Cash.Proof.left0 _ _ _ _ _ q1896 (@Cash.Proof.aj ℝ q6 q1897 q858)
   let q1899 := Cash.Proof.node q1897 q858
   have q1900 := Cash.Proof.left1 _ _ _ _ _ q1898 (@Cash.Proof.aj ℝ q6 q1079 q1899)
   have q1901 := @Cash.Proof.cLeaf ℝ q6 q913 (⟨32, 0, 0⟩) (⟨0, 32, 0⟩) rfl
   have q1902 := @Cash.Proof.cLeaf ℝ q6 q947 (⟨25600038399744, 0, 0⟩) (⟨0, 25600038399744, 0⟩) rfl
   have q1903 := @Cash.Proof.left0 ℝ _ q953 q11 q1275 Cash.Proof.z q11 q1902 (@Cash.Proof.azl ℝ q6 q11)
   have q1904 := @Cash.Proof.both ℝ _ q928 q1124 q1592 q1275 Cash.Proof.z q11 q11 q1901 q1903 (@Cash.Proof.azl ℝ q6 q11)
   have q1905 := @Cash.Proof.cLeaf ℝ q6 q1043 (⟨3200004799968, 0, 0⟩) (⟨0, 3200004799968, 0⟩) rfl
   have q1906 := @Cash.Proof.left1 ℝ _ q1024 q1049 q1343 Cash.Proof.z q1024 q1905 (@Cash.Proof.azr ℝ q6 q1024)
   have q1907 := @Cash.Proof.both ℝ _ (Cash.Proof.node q928 q1124) q1083 q1869 q1343 q11 q1024 (Cash.Proof.node q11 q1024) q1904 q1906 (@Cash.Proof.aj ℝ q6 q11 q1024)
   have q1908 := Cash.Proof.both _ _ _ _ _ _ _ q1900 q1907 (@Cash.Proof.aj ℝ _ _ _)
   have q1909 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1116 q494) (Cash.Proof.node (Cash.Proof.node q1079 q1899) (Cash.Proof.node q11 q1024))
   have q1910 := @Cash.Proof.cLeaf ℝ q6 q719 (⟨0, 10240000, 0⟩) (⟨10240000, 0, 0⟩) rfl
   have q1911 := @Cash.Proof.right0 ℝ _ q1159 q1179 q855 Cash.Proof.z q1179 q1910 (@Cash.Proof.azl ℝ q6 q1179)
   have q1912 := @Cash.Proof.cLeaf ℝ q6 q107 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q1913 := @Cash.Proof.cLeaf ℝ q6 q252 (⟨0, 12800019199872, 0⟩) (⟨12800019199872, 0, 0⟩) rfl
   have q1914 := Cash.Proof.both _ _ _ _ _ _ _ q1912 q1913 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1915 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨0, 12800019199872, 0⟩) (⟨6720010079932800, 0, 0⟩) (⟨6707210060732928, 0, 0⟩) rfl
   let q1916 := Cash.Proof.leaf ⟨6707210060732928, 0, 0⟩ q249
   have q1917 := Cash.Proof.right0 _ _ _ _ _ q1915 (@Cash.Proof.aj ℝ q6 q1916 q1243)
   let q1918 := Cash.Proof.node q1916 q1243
   have q1919 := Cash.Proof.both _ _ _ _ _ _ _ q1917 q1914 (@Cash.Proof.azr ℝ q6 q1918)
   have q1920 := Cash.Proof.both _ _ _ _ _ _ _ q1911 q1919 (@Cash.Proof.aj ℝ q6 q1179 q1918)
   have q1921 := @Cash.Proof.aLeaf ℝ q6 q655 (⟨0, 92160000, 0⟩) (⟨100000000, 0, 0⟩) (⟨7840000, 0, 0⟩) rfl
   have q1922 := Cash.Proof.both _ _ _ _ _ _ _ q1920 q1921 (@Cash.Proof.aj ℝ _ _ _)
   have q1923 := @Cash.Proof.cLeaf ℝ q6 q861 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q1924 := @Cash.Proof.right1 ℝ _ q1858 q1633 q869 Cash.Proof.z q1858 q1923 (@Cash.Proof.azr ℝ q6 q1858)
   have q1925 := @Cash.Proof.right1 ℝ _ q1413 q1860 q869 q1858 (Cash.Proof.node q1413 q1858) q1924 (@Cash.Proof.aj ℝ q6 q1413 q1858)
   have q1926 := @Cash.Proof.cLeaf ℝ q6 q704 (⟨0, 400000599996, 0⟩) (⟨400000599996, 0, 0⟩) rfl
   have q1927 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 64000150000, 0⟩) (⟨93600149999, 0, 0⟩) (⟨29599999999, 0, 0⟩) rfl
   let q1928 := Cash.Proof.leaf ⟨29599999999, 0, 0⟩ q13
   have q1929 := Cash.Proof.both _ _ _ _ _ _ _ q1926 q1927 (@Cash.Proof.azl ℝ q6 q1928)
   have q1930 := Cash.Proof.right0 _ _ _ _ _ q1929 (@Cash.Proof.aj ℝ q6 q1928 q1805)
   have q1931 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1413 q1858) (Cash.Proof.node q1928 q1805)
   have q1932 := Cash.Proof.both _ _ _ _ _ _ _ q1922 (Cash.Proof.both _ _ _ _ _ _ _ q1925 q1930 q1931) (@Cash.Proof.aj ℝ _ _ _)
   have q1933 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.left1 _ _ _ _ _ q1908 q1909) q1932 (@Cash.Proof.aj ℝ _ _ _)
   let q1934 := Cash.Proof.node q1380 q468
   have q1935 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q468 q1380) (@Cash.Proof.aj ℝ q6 q1934 q983)
   let q1936 := Cash.Proof.node q1934 q983
   have q1937 := Cash.Proof.right0 _ _ _ _ _ q1935 (@Cash.Proof.aj ℝ q6 q1936 q1557)
   let q1938 := Cash.Proof.node q1936 q1557
   have q1939 := Cash.Proof.left0 _ _ _ _ _ q1937 (@Cash.Proof.aj ℝ q6 q1938 q537)
   let q1940 := Cash.Proof.node q1938 q537
   have q1941 := Cash.Proof.left1 _ _ _ _ _ q1939 (@Cash.Proof.aj ℝ q6 q1145 q1940)
   have q1942 := @Cash.Proof.aj ℝ q6 q1879 (Cash.Proof.node q1145 q1940)
   have q1943 := @Cash.Proof.aLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 246703928064109981279887600000, 17856⟩) (⟨0, 3559185338734408200000, 17856⟩)
     (⟨0, 246703931623295320014295800000, 17856⟩) rfl
   have q1944 := @Cash.Proof.aj ℝ q6 q1246 (Cash.Proof.leaf ⟨0, 246703931623295320014295800000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q1945 := Cash.Proof.node q1246 (Cash.Proof.leaf ⟨0, 246703931623295320014295800000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q1946 := Cash.Proof.node q238 q1584
   have q1947 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1943 q1944) (@Cash.Proof.aj ℝ q6 q238 q1584) (@Cash.Proof.aj ℝ q6 q1945 q1946)
   let q1948 := Cash.Proof.node q1160 q1068
   have q1949 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q1068 q1160) (@Cash.Proof.aj ℝ q6 q941 q1948)
   let q1950 := Cash.Proof.node q941 q1948
   have q1951 := Cash.Proof.right1 _ _ _ _ _ q1949 (@Cash.Proof.aj ℝ q6 q1886 q1950)
   have q1952 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q1945 q1946) (Cash.Proof.node q1886 q1950)
   have q1953 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right1 _ _ _ _ _ q1941 q1942) (Cash.Proof.both _ _ _ _ _ _ _ q1947 q1951 q1952) (@Cash.Proof.aj ℝ _ _ _)
   have q1954 := Cash.Proof.both _ _ _ _ _ _ _ q1933 q1953 (@Cash.Proof.aj ℝ _ _ _)
   have q1956 := @Cash.Proof.aLeaf ℝ q6 q510 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q1957 := @Cash.Proof.cLeaf ℝ q6 q510 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q1958 := Cash.Proof.pre (Cash.L.Lg q1469) 1 Cash.Proof.eps
   let q1959 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1958
   have q1960 := Cash.Proof.left0 _ _ _ _ _ q1957 (@Cash.Proof.azl ℝ q6 q1959)
   have q1961 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q506) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1469) q1500 q1956 q1960
   have q1962 := @Cash.Proof.cLeaf ℝ q6 q1958 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1963 := Cash.Proof.both _ _ _ _ _ _ _ q1957 q1962 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1964 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q510) rfl
   have q1965 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1958) rfl
   have q1966 := Cash.Proof.mulL _ _ _ _ _ _ q1964 q1965 (@Cash.Proof.aj ℝ _ q511 _)
   have q1967 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q1966 (Cash.L.negD _ _ 4 q1963 (Cash.L.packD _ _ q1961))
   have q1968 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q511 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1958)) Cash.Proof.Kind.eq q1967
   have q1969 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 640000, 0⟩) (⟨0, 640000, 0⟩) (@Cash.Proof.epsR ℝ q6 q510) rfl
   have q1970 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 640000, 0⟩) (⟨320000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1958) rfl
   have q1971 := Cash.Proof.mulL _ _ _ _ _ _ q1969 q1970 (@Cash.Proof.aj ℝ _ _ _)
   let q1973 := Cash.Proof.pre (Cash.L.Lg q744) 1 Cash.Proof.eps
   let q1974 := Cash.Proof.pre (Cash.L.Lg q746) 1 Cash.Proof.eps
   let q1975 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1974
   let q1976 := Cash.Proof.node q211 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q1973) q1975)
   have q1977 := @Cash.Proof.cLeaf ℝ q6 q1974 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q1978 := Cash.Proof.leaf ⟨1, 0, 0⟩ q1973
   have q1979 := Cash.Proof.left1 _ _ _ _ _ q1977 (@Cash.Proof.azr ℝ q6 q1978)
   have q1980 := Cash.Proof.both _ _ _ _ _ _ _ q209 q1979 (@Cash.Proof.azl ℝ q6 q1978)
   have q1981 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q746) q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q744) q782 (@Cash.Proof.ajs ℝ q6 q1975 q211) q1980
   have q1982 := @Cash.L.weaken ℝ _ q744 1 3 rfl (Cash.L.refute _ _ q784)
   have q1983 := @Cash.Proof.cLeaf ℝ q6 q1973 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q1984 := @Cash.Proof.cLeaf ℝ q6 q1974 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q1985 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q1973) q1975 q1978 (Cash.Proof.leaf ⟨0, 1, 0⟩ q1974) Cash.Proof.z Cash.Proof.z Cash.Proof.z q1983 q1984 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1986 := Cash.Proof.both _ _ _ _ _ _ _ q543 q1985 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q1988 := fun (q1972 : Cash.L.D q1976 3) => Cash.L.orClash _ _ _ _ q1981 q1982 (Cash.L.negD _ _ _ q1986 q1972)
   have q1989 := @Cash.L.unpackD ℝ q6 q1976 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1988)
   have q1990 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000000, 0⟩) (⟨0, 800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q1991 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 800000000, 0⟩) (⟨800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1973) rfl
   have q1992 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000000, 0⟩) (⟨0, 800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1974) (@Eq.refl Bool true)
   let q1993 := Cash.Proof.leaf ⟨800000000, 0, 0⟩ q1973
   let q1994 := Cash.Proof.leaf ⟨0, 800000000, 0⟩ q1974
   have q1995 := Cash.Proof.mulL _ _ _ _ _ _ q1991 q1992 (@Cash.Proof.aj ℝ q6 q1993 q1994)
   let q1996 := Cash.Proof.leaf ⟨0, 800000000, 0⟩ q13
   have q1997 := @Cash.Proof.aj ℝ q6 q1996 (Cash.Proof.node q1993 q1994)
   have q1998 := Cash.Proof.heqMul _ _ _ q1989 (Cash.Proof.mulL _ _ _ _ _ _ q1990 q1995 q1997)
   have q1999 := @Cash.Proof.aLeaf ℝ q6 q716 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2000 := @Cash.Proof.cLeaf ℝ q6 q716 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2001 := Cash.Proof.pre (Cash.L.Lg q1478) 1 Cash.Proof.eps
   let q2002 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2001
   have q2003 := Cash.Proof.left0 _ _ _ _ _ q2000 (@Cash.Proof.azl ℝ q6 q2002)
   have q2004 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q715) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1478) q1480 q1999 q2003
   have q2005 := @Cash.Proof.cLeaf ℝ q6 q2001 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2006 := Cash.Proof.both _ _ _ _ _ _ _ q2000 q2005 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2007 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q716) rfl
   have q2008 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2001) rfl
   let q2009 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2001
   have q2010 := Cash.Proof.mulL _ _ _ _ _ _ q2007 q2008 (@Cash.Proof.aj ℝ q6 q717 q2009)
   have q2011 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2010 (Cash.L.negD _ _ 4 q2006 (Cash.L.packD _ _ q2004))
   have q2012 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q717 q2009) Cash.Proof.Kind.eq q2011
   have q2013 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10240000, 0⟩) (⟨0, 10240000, 0⟩) (@Cash.Proof.epsR ℝ q6 q716) rfl
   have q2014 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 10240000, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2001) rfl
   let q2015 := Cash.Proof.leaf ⟨0, 10240000, 0⟩ q716
   let q2016 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q2001
   have q2017 := Cash.Proof.mulL _ _ _ _ _ _ q2013 q2014 (@Cash.Proof.aj ℝ q6 q2015 q2016)
   have q2018 := Cash.Proof.hadd _ _ _ _ _ q1998 (Cash.Proof.heqMul _ _ _ q2012 q2017) (@Cash.Proof.both ℝ _ q1996 _ q2015 q2016 _ _ _ (@Cash.Proof.ajs ℝ _ q1996 q2015) (@Cash.Proof.left0 ℝ _ q1993 q1994 q2016 _ _
     (@Cash.Proof.aj ℝ _ q1993 q2016) (@Cash.Proof.aj ℝ _ _ q1994)) (@Cash.Proof.aj ℝ _ _ _))
   let q2020 := Cash.Proof.node (Cash.Proof.node q110 q1220) q1565
   have q2025 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q2026 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q109) rfl
   have q2027 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1219) rfl
   let q2028 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q109
   let q2029 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q1219
   have q2030 := Cash.Proof.mulL _ _ _ _ _ _ q2026 q2027 (@Cash.Proof.aj ℝ q6 q2028 q2029)
   have q2031 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2028 q2029) (Cash.Proof.leaf ⟨10000, 0, 0⟩ q1564)
   have q2035 := @Cash.Proof.aLeaf ℝ q6 q1564 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2036 := @Cash.Proof.cLeaf ℝ q6 q1564 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2037 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1348)
   have q2038 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q47) q154 q2035 (Cash.Proof.left0 _ _ _ _ _ q2036 q2037)
   have q2039 := @Cash.Proof.cLeaf ℝ q6 q1348 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2040 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1564) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1348) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1564) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1348) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2036 q2039
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2041 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q2042 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1348) rfl
   let q2043 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1348
   have q2044 := Cash.Proof.mulL _ _ _ _ _ _ q2041 q2042 (@Cash.Proof.aj ℝ q6 q1569 q2043)
   have q2045 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2044 (Cash.L.negD _ _ 4 q2040 (Cash.L.packD _ _ q2038))
   have q2046 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1569 q2043) Cash.Proof.Kind.eq q2045
   have q2047 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 8192, 0⟩) (⟨0, 8192, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q2048 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 8192, 0⟩) (⟨4096, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1348) rfl
   let q2049 := Cash.Proof.leaf ⟨4096, 0, 0⟩ q1348
   have q2050 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 8192, 0⟩ q1564) q2049
   have q2051 := Cash.Proof.heqMul _ _ _ q2046 (Cash.Proof.mulL _ _ _ _ _ _ q2047 q2048 q2050)
   have q2052 := @Cash.Proof.aLeaf ℝ q6 q584 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2053 := @Cash.Proof.cLeaf ℝ q6 q584 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2054 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q584) q1777 (Cash.Proof.leaf ⟨2, 0, 0⟩ q584) Cash.Proof.z q1777 q2053 (@Cash.Proof.azl ℝ q6 q1777)
   have q2055 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q583) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q756) q758 q2052 q2054
   have q2056 := Cash.Proof.both _ _ _ _ _ _ _ q2053 q1785 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2057 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q584) rfl
   have q2058 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1776) rfl
   let q2059 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1776
   have q2060 := Cash.Proof.mulL _ _ _ _ _ _ q2057 q2058 (@Cash.Proof.aj ℝ q6 q585 q2059)
   have q2061 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2060 (Cash.L.negD _ _ 4 q2056 (Cash.L.packD _ _ q2055))
   have q2062 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q585 q2059) Cash.Proof.Kind.eq q2061
   have q2063 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12800000000, 0⟩) (⟨0, 12800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q584) rfl
   have q2064 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12800000000, 0⟩) (⟨6400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1776) rfl
   let q2065 := Cash.Proof.leaf ⟨0, 12800000000, 0⟩ q584
   let q2066 := Cash.Proof.leaf ⟨6400000000, 0, 0⟩ q1776
   have q2067 := Cash.Proof.mulL _ _ _ _ _ _ q2063 q2064 (@Cash.Proof.aj ℝ q6 q2065 q2066)
   have q2068 := Cash.Proof.hadd _ _ _ _ _ q2051 (Cash.Proof.heqMul _ _ _ q2062 q2067) (@Cash.Proof.right1 ℝ _ q2065 q2066 _ _ _ (@Cash.Proof.left1 ℝ _ _ q2049 q2066 _ _ (@Cash.Proof.aj ℝ _ q2049 q2066) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q2065 _))
   have q2069 := @Cash.Proof.aLeaf ℝ q6 q1164 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2070 := @Cash.Proof.cLeaf ℝ q6 q1164 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2071 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1404)
   have q2072 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q284) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q282) q340 q2069 (Cash.Proof.left0 _ _ _ _ _ q2070 q2071)
   have q2073 := @Cash.Proof.cLeaf ℝ q6 q1404 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2074 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1164) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1404) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1164) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1404) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2070 q2073
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2075 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1164) rfl
   have q2076 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1404) rfl
   let q2077 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1404
   have q2078 := Cash.Proof.mulL _ _ _ _ _ _ q2075 q2076 (@Cash.Proof.aj ℝ q6 q1165 q2077)
   have q2079 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2078 (Cash.L.negD _ _ 4 q2074 (Cash.L.packD _ _ q2072))
   have q2080 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1165 q2077) Cash.Proof.Kind.eq q2079
   have q2081 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3276804915167232, 0⟩) (⟨0, 3276804915167232, 0⟩) (@Cash.Proof.epsR ℝ q6 q1164) rfl
   have q2082 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3276804915167232, 0⟩) (⟨1638402457583616, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1404) rfl
   let q2083 := Cash.Proof.leaf ⟨0, 3276804915167232, 0⟩ q1164
   let q2084 := Cash.Proof.leaf ⟨1638402457583616, 0, 0⟩ q1404
   have q2085 := Cash.Proof.mulL _ _ _ _ _ _ q2081 q2082 (@Cash.Proof.aj ℝ q6 q2083 q2084)
   let q2087 := Cash.Proof.pre (Cash.L.Lg q23) 1 Cash.Proof.eps
   let q2088 := Cash.Proof.node q1420 (Cash.Proof.node q1569 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2087))
   have q2089 := @Cash.Proof.cLeaf ℝ q6 q1419 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2090 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2087
   have q2091 := Cash.Proof.left0 _ _ _ _ _ q1570 (@Cash.Proof.azl ℝ q6 q2090)
   have q2092 := Cash.Proof.both _ _ _ _ _ _ _ q2089 q2091 (@Cash.Proof.azl ℝ q6 q2090)
   have q2093 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q25) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q23) q184
     (@Cash.Proof.aj ℝ q6 q1420 q1569) q2092
   have q2095 := @Cash.Proof.cLeaf ℝ q6 q1564 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2096 := @Cash.Proof.cLeaf ℝ q6 q2087 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2097 := Cash.Proof.both _ _ _ _ _ _ _ q2095 q2096 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2098 := Cash.Proof.both _ _ _ _ _ _ _ q1423 q2097 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2102 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q1419) rfl
   have q2103 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q1564) rfl
   have q2104 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2087) rfl
   have q2105 := Cash.Proof.mulL _ _ _ _ _ _ q2103 q2104 (@Cash.Proof.aj ℝ _ _ _)
   let q2106 := Cash.Proof.leaf ⟨0, 16, 0⟩ q1419
   let q2107 := Cash.Proof.leaf ⟨16, 0, 0⟩ q2087
   have q2108 := @Cash.Proof.aj ℝ q6 q2106 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 16, 0⟩ q1564) q2107)
   let q2111 := Cash.Proof.node q2083 q2106
   have q2112 := @Cash.Proof.aLeaf ℝ q6 q1564 (⟨0, 8192, 0⟩) (⟨0, 16, 0⟩) (⟨0, 8208, 0⟩) rfl
   let q2113 := Cash.Proof.node q2049 q2066
   let q2114 := Cash.Proof.node q2084 q2107
   let q2115 := Cash.Proof.leaf ⟨0, 8208, 0⟩ q1564
   let q2116 := Cash.Proof.node q2113 q2114
   have q2117 := Cash.Proof.both _ _ _ _ _ _ _ q2112 (@Cash.Proof.aj ℝ q6 q2113 q2114) (@Cash.Proof.aj ℝ q6 q2115 q2116)
   have q2118 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2065 q2111) (Cash.Proof.node q2115 q2116)
   have q2119 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2065 q2111) q2117 q2118
   let q2121 := Cash.Proof.node q2065 q2028
   have q2122 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2028 q2065) (@Cash.Proof.aj ℝ q6 q2121 q2015)
   let q2123 := Cash.Proof.leaf ⟨0, 640000, 0⟩ q510
   let q2124 := Cash.Proof.node q2121 q2015
   have q2125 := Cash.Proof.left1 _ _ _ _ _ q2122 (@Cash.Proof.aj ℝ q6 q2123 q2124)
   let q2126 := Cash.Proof.node q2106 q2029
   have q2127 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2029 q2106) (@Cash.Proof.aj ℝ q6 q2126 q1996)
   let q2128 := Cash.Proof.node q2126 q1996
   have q2129 := Cash.Proof.right1 _ _ _ _ _ q2127 (@Cash.Proof.aj ℝ q6 q2083 q2128)
   let q2130 := Cash.Proof.node q2123 q2124
   have q2131 := @Cash.Proof.aj ℝ q6 q2130 (Cash.Proof.node q2083 q2128)
   have q2132 := @Cash.Proof.aLeaf ℝ q6 q1564 (⟨10000, 0, 0⟩) (⟨0, 8208, 0⟩) (⟨1792, 0, 0⟩) rfl
   let q2133 := Cash.Proof.node q1993 q2016
   let q2134 := Cash.Proof.leaf ⟨1792, 0, 0⟩ q1564
   have q2135 := Cash.Proof.left1 _ _ _ _ _ q2132 (@Cash.Proof.aj ℝ q6 q2133 q2134)
   let q2136 := Cash.Proof.leaf ⟨320000, 0, 0⟩ q1958
   let q2137 := Cash.Proof.node q2133 q2134
   have q2138 := Cash.Proof.left1 _ _ _ _ _ q2135 (@Cash.Proof.aj ℝ q6 q2136 q2137)
   let q2139 := Cash.Proof.node q2136 q2137
   have q2140 := Cash.Proof.right0 _ _ _ _ _ q2138 (@Cash.Proof.aj ℝ q6 q2139 q2116)
   have q2141 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2139 q2116) q1994
   have q2142 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2125 q2129 q2131) (Cash.Proof.left0 _ _ _ _ _ q2140 q2141) (@Cash.Proof.aj ℝ _ _ _)
   let q2144 := Cash.Proof.pre (Cash.L.Lg q742) 1 Cash.Proof.eps
   have q2145 := @Cash.Proof.aLeaf ℝ q6 q2144 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2146 := @Cash.Proof.cLeaf ℝ q6 q2144 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2147 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q441)
   have q2148 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q742) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q436) q790 q2145 (Cash.Proof.left1 _ _ _ _ _ q2146 q2147)
   have q2149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨200000000, 0, 0⟩) (⟨200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q441) rfl
   have q2150 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨200000000, 0, 0⟩) (⟨0, 400000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2144) (@Eq.refl Bool true)
   let q2151 := Cash.Proof.leaf ⟨200000000, 0, 0⟩ q441
   let q2152 := Cash.Proof.leaf ⟨0, 400000000, 0⟩ q2144
   have q2153 := Cash.Proof.mulL _ _ _ _ _ _ q2149 q2150 (@Cash.Proof.aj ℝ q6 q2151 q2152)
   have q2154 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2148)) q2153
   have q2155 := Cash.Proof.certify Cash.Proof.Kind.eq _ _ _ (@Cash.Proof.normSub ℝ _ _ _ _ _ _ (@Cash.Proof.normNeg ℝ _ _ q1222 _ (@Cash.Proof.normAtom ℝ q6 (Real.log q50)) q1232) (@Cash.Proof.normNeg ℝ _ _ q1455 _
     (@Cash.Proof.normAtom ℝ _ _) q1548) (@Cash.Proof.ajs ℝ _ _ _)) (And.right (And.right (Cash.L.Rules.inv q50)))
   have q2156 := Cash.L.negD _ _ 4 (@Cash.Proof.both ℝ _ _ _ q1455 q1222 _ _ _ q1544 q1225 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) (Cash.L.packD _ _ q2155)
   have q2157 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1455 q1222) Cash.Proof.Kind.eq q2156
   have q2158 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1454) rfl
   have q2159 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1221) rfl
   let q2160 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q1454
   let q2161 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q1221
   have q2162 := Cash.Proof.mulL _ _ _ _ _ _ q2158 q2159 (@Cash.Proof.aj ℝ q6 q2160 q2161)
   have q2163 := Cash.Proof.hadd _ _ _ _ _ q2154 (Cash.Proof.heqMul _ _ _ q2157 q2162) (@Cash.Proof.right1 ℝ _ q2160 q2161 _ _ _ (@Cash.Proof.left1 ℝ _ q2151 q2152 q2161 _ _ (@Cash.Proof.ajs ℝ _ q2152 q2161) (@Cash.Proof.aj ℝ _ q2151 _))
     (@Cash.Proof.aj ℝ _ q2160 _))
   let q2164 := Cash.Proof.pre (Cash.L.Lg q272) 1 Cash.Proof.eps
   have q2165 := @Cash.Proof.aLeaf ℝ q6 q2164 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2166 := @Cash.Proof.cLeaf ℝ q6 q2164 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2167 := Cash.Proof.pre (Cash.L.Lg q270) 1 Cash.Proof.eps
   let q2168 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2167
   have q2169 := Cash.Proof.left1 _ _ _ _ _ q2166 (@Cash.Proof.azr ℝ q6 q2168)
   have q2170 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q272) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q270) q364 q2165 q2169
   have q2171 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨51200076799488, 0, 0⟩) (⟨51200076799488, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2167) (@Eq.refl Bool true)
   have q2172 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨51200076799488, 0, 0⟩) (⟨0, 102400153598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q2164) (@Eq.refl Bool true)
   let q2173 := Cash.Proof.leaf ⟨51200076799488, 0, 0⟩ q2167
   let q2174 := Cash.Proof.leaf ⟨0, 102400153598976, 0⟩ q2164
   have q2175 := Cash.Proof.mulL _ _ _ _ _ _ q2171 q2172 (@Cash.Proof.aj ℝ q6 q2173 q2174)
   have q2176 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2170)) q2175
   let q2177 := Cash.Proof.node q2174 q2161
   have q2178 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2161 q2174) (@Cash.Proof.aj ℝ q6 q2177 q2152)
   let q2179 := Cash.Proof.node q2151 q2173
   let q2180 := Cash.Proof.node q2177 q2152
   have q2181 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2151 q2173) q2178 (@Cash.Proof.aj ℝ q6 q2179 q2180)
   have q2182 := @Cash.Proof.aj ℝ q6 q2160 (Cash.Proof.node q2179 q2180)
   have q2183 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2163 q2176 (Cash.Proof.left1 _ _ _ _ _ q2181 q2182)
   have q2186 := fun (q2184 : Cash.L.D q823 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q738) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q438) q814 q818 _ _ 5 2 (@Cash.L.topD ℝ q6 q738)
     (Cash.L.refute _ _ q794) q813 (@Cash.L.negD ℝ _ q823 _ 1 q821 q2184) rfl
   have q2187 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q444) q817) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q821 (Cash.L.refute _ _ q2186))
   have q2188 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q444) rfl
   have q2189 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨100000000, 0, 0⟩) (⟨100000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q816) rfl
   have q2190 := Cash.Proof.mulL _ _ _ _ _ _ q2188 q2189 (@Cash.Proof.aj ℝ _ _ _)
   have q2191 := Cash.Proof.hmul _ _ _ _ _ q2187 (@Cash.Proof.hpos ℝ q6 (⟨100000000, 0, 0⟩) rfl) q2190
   let q2193 := Cash.Proof.pre (Cash.L.Lg q1474) 1 Cash.Proof.eps
   let q2194 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2193
   let q2195 := Cash.Proof.node q724 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q458) q2194)
   have q2196 := @Cash.Proof.cLeaf ℝ q6 q2193 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2197 := Cash.Proof.leaf ⟨1, 0, 0⟩ q458
   have q2198 := Cash.Proof.left1 _ _ _ _ _ q2196 (@Cash.Proof.azr ℝ q6 q2197)
   have q2199 := Cash.Proof.both _ _ _ _ _ _ _ q726 q2198 (@Cash.Proof.azl ℝ q6 q2197)
   have q2200 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1474) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q454) q1492
     (@Cash.Proof.ajs ℝ q6 q2194 q724) q2199
   have q2201 := @Cash.L.weaken ℝ _ q454 1 3 rfl (Cash.L.refute _ _ q1494)
   have q2202 := @Cash.Proof.cLeaf ℝ q6 q655 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2203 := @Cash.Proof.cLeaf ℝ q6 q458 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2204 := @Cash.Proof.cLeaf ℝ q6 q2193 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2205 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q458) q2194 q2197 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2193) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2203 q2204 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2206 := Cash.Proof.both _ _ _ _ _ _ _ q2202 q2205 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2208 := fun (q2192 : Cash.L.D q2195 3) => Cash.L.orClash _ _ _ _ q2200 q2201 (Cash.L.negD _ _ _ q2206 q2192)
   have q2209 := @Cash.L.unpackD ℝ q6 q2195 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2208)
   have q2210 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   have q2211 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q458) rfl
   have q2212 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 2560000, 0⟩) (⟨0, 2560000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2193) rfl
   let q2213 := Cash.Proof.leaf ⟨2560000, 0, 0⟩ q458
   let q2214 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q2193
   have q2215 := Cash.Proof.mulL _ _ _ _ _ _ q2211 q2212 (@Cash.Proof.aj ℝ q6 q2213 q2214)
   let q2216 := Cash.Proof.leaf ⟨0, 2560000, 0⟩ q655
   have q2217 := @Cash.Proof.aj ℝ q6 q2216 (Cash.Proof.node q2213 q2214)
   have q2218 := Cash.Proof.heqMul _ _ _ q2209 (Cash.Proof.mulL _ _ _ _ _ _ q2210 q2215 q2217)
   have q2219 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q2191 q2218 (@Cash.Proof.both ℝ _ _ _ q2216 _ _ _ _ (@Cash.Proof.aj ℝ _ _ q2216) (@Cash.Proof.right0 ℝ _ q2213 q2214 _ _ _ (@Cash.Proof.aj ℝ _ _ q2213)
     (@Cash.Proof.aj ℝ _ _ q2214)) (@Cash.Proof.aj ℝ _ _ _))
   let q2221 := Cash.Proof.node (Cash.Proof.node q489 q211) (Cash.Proof.leaf ⟨0, 1, 0⟩ q975)
   have q2222 := @Cash.Proof.cLeaf ℝ q6 q488 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2223 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q488) q14 q489 q211 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2222 q209 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2224 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q975)
   have q2225 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q484) q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q599) q623 (@Cash.Proof.aj ℝ q6 q489 q211) (Cash.Proof.left0 _ _ _ _ _ q2223 q2224)
   have q2226 := @Cash.L.weaken ℝ _ q599 1 3 rfl (Cash.L.refute _ _ q625)
   have q2227 := @Cash.Proof.cLeaf ℝ q6 q975 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2228 := @Cash.Proof.cLeaf ℝ q6 q488 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2229 := @Cash.Proof.both ℝ _ q489 q211 (Cash.Proof.leaf ⟨0, 1, 0⟩ q488) q14 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2228 q543 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2230 := Cash.Proof.both _ _ _ _ _ _ _ q2229 q2227 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2232 := fun (q2220 : Cash.L.D q2221 3) => Cash.L.orClash _ _ _ _ q2225 q2226 (Cash.L.negD _ _ _ q2230 q2220)
   have q2233 := @Cash.L.unpackD ℝ q6 q2221 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2232)
   have q2234 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q975) rfl
   have q2235 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q488) rfl
   have q2236 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 25600000000, 0⟩) (⟨0, 25600000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   let q2237 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q488
   let q2238 := Cash.Proof.leaf ⟨0, 25600000000, 0⟩ q13
   have q2239 := Cash.Proof.mulL _ _ _ _ _ _ q2235 q2236 (@Cash.Proof.aj ℝ q6 q2237 q2238)
   let q2240 := Cash.Proof.leaf ⟨25600000000, 0, 0⟩ q975
   have q2241 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2237 q2238) q2240
   have q2242 := Cash.Proof.heqMul _ _ _ q2233 (Cash.Proof.mulL _ _ _ _ _ _ q2239 q2234 q2241)
   have q2243 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q2219 q2242 (@Cash.Proof.both ℝ _ _ _ _ q2240 _ _ _ (@Cash.Proof.both ℝ _ _ q2216 q2237 q2238 _ _ _ (@Cash.Proof.aj ℝ _ _ q2237) (@Cash.Proof.aj ℝ _ q2216 q2238)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ q2214 q2240 _ _ (@Cash.Proof.aj ℝ _ _ q2240) (@Cash.Proof.aj ℝ _ _ q2214)) (@Cash.Proof.aj ℝ _ _ _))
   let q2244 := Cash.Proof.pre (Cash.L.Lg q1462) 1 Cash.Proof.eps
   have q2245 := @Cash.Proof.aLeaf ℝ q6 q2244 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2246 := @Cash.Proof.cLeaf ℝ q6 q2244 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2247 := @Cash.Proof.left1 ℝ _ q1545 (Cash.Proof.leaf ⟨0, 2, 0⟩ q2244) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2244) Cash.Proof.z q1545 q2246 (@Cash.Proof.azr ℝ q6 q1545)
   have q2248 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1462) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1457) q1520 q2245 q2247
   have q2249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10000, 0, 0⟩) (⟨10000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1458) rfl
   have q2250 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨10000, 0, 0⟩) (⟨0, 20000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2244) (@Eq.refl Bool true)
   let q2251 := Cash.Proof.leaf ⟨10000, 0, 0⟩ q1458
   let q2252 := Cash.Proof.leaf ⟨0, 20000, 0⟩ q2244
   have q2253 := Cash.Proof.mulL _ _ _ _ _ _ q2249 q2250 (@Cash.Proof.aj ℝ q6 q2251 q2252)
   have q2254 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2248)) q2253
   let q2256 := Cash.Proof.pre (Cash.L.Lg q750) 1 Cash.Proof.eps
   let q2257 := Cash.Proof.pre (Cash.L.Lg q752) 1 Cash.Proof.eps
   let q2258 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2257
   let q2259 := Cash.Proof.node q211 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ q2256) q2258)
   have q2260 := @Cash.Proof.cLeaf ℝ q6 q2257 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2261 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2256
   have q2262 := Cash.Proof.left1 _ _ _ _ _ q2260 (@Cash.Proof.azr ℝ q6 q2261)
   have q2263 := Cash.Proof.both _ _ _ _ _ _ _ q209 q2262 (@Cash.Proof.azl ℝ q6 q2261)
   have q2264 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q752) q483 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q750) q770 (@Cash.Proof.ajs ℝ q6 q2258 q211) q2263
   have q2265 := @Cash.L.weaken ℝ _ q750 1 3 rfl (Cash.L.refute _ _ q772)
   have q2266 := @Cash.Proof.cLeaf ℝ q6 q2256 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2267 := @Cash.Proof.cLeaf ℝ q6 q2257 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2268 := Cash.Proof.both _ _ _ _ _ _ _ q2266 q2267 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2269 := Cash.Proof.both _ _ _ _ _ _ _ q543 q2268 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2271 := fun (q2255 : Cash.L.D q2259 3) => Cash.L.orClash _ _ _ _ q2264 q2265 (Cash.L.negD _ _ _ q2269 q2255)
   have q2272 := @Cash.L.unpackD ℝ q6 q2259 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2271)
   have q2273 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 3200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q13) rfl
   have q2274 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2256) rfl
   have q2275 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 3200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2257) rfl
   have q2276 := Cash.Proof.mulL _ _ _ _ _ _ q2274 q2275 (@Cash.Proof.aj ℝ _ _ _)
   let q2277 := Cash.Proof.leaf ⟨3200000000, 0, 0⟩ q2256
   let q2278 := Cash.Proof.leaf ⟨0, 3200000000, 0⟩ q2257
   have q2279 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 3200000000, 0⟩ q13) (Cash.Proof.node q2277 q2278)
   have q2280 := Cash.Proof.heqMul _ _ _ q2272 (Cash.Proof.mulL _ _ _ _ _ _ q2273 q2276 q2279)
   have q2281 := Cash.Proof.hadd _ _ _ _ _ q2254 q2280 (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q2251 q2252 q2277 q2278 _ _ _ (@Cash.Proof.aj ℝ _ q2251 q2277) (@Cash.Proof.aj ℝ _ q2252 q2278) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   have q2282 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 25600000000, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 28800000000, 0⟩) rfl
   let q2283 := Cash.Proof.leaf ⟨0, 28800000000, 0⟩ q13
   have q2284 := Cash.Proof.left1 _ _ _ _ _ q2282 (@Cash.Proof.aj ℝ q6 q2216 q2283)
   let q2285 := Cash.Proof.leaf ⟨0, 100000000, 0⟩ q444
   let q2286 := Cash.Proof.node q2285 q2237
   let q2287 := Cash.Proof.node q2216 q2283
   have q2288 := Cash.Proof.left1 _ _ _ _ _ q2284 (@Cash.Proof.aj ℝ q6 q2286 q2287)
   let q2289 := Cash.Proof.node (Cash.Proof.node (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q816) q2213) q2240
   let q2290 := Cash.Proof.node q2251 q2277
   let q2291 := Cash.Proof.node q2214 q2278
   have q2292 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2214 q2278) (@Cash.Proof.aj ℝ q6 q2252 q2291)
   let q2293 := Cash.Proof.node q2289 q2290
   let q2294 := Cash.Proof.node q2252 q2291
   have q2295 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2289 q2290) q2292 (@Cash.Proof.aj ℝ q6 q2293 q2294)
   have q2296 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2286 q2287) (Cash.Proof.node q2293 q2294)
   have q2297 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2243 q2281 (Cash.Proof.both _ _ _ _ _ _ _ q2288 q2295 q2296)
   let q2298 := Cash.Proof.pre (Cash.L.Lg q278) 1 Cash.Proof.eps
   have q2299 := @Cash.Proof.aLeaf ℝ q6 q2298 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2300 := @Cash.Proof.cLeaf ℝ q6 q2298 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2301 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q527)
   have q2302 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q278) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q276) q352 q2299 (Cash.Proof.left1 _ _ _ _ _ q2300 q2301)
   have q2303 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨204800307197952, 0, 0⟩) (⟨204800307197952, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q527) rfl
   have q2304 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨204800307197952, 0, 0⟩) (⟨0, 409600614395904, 0⟩) (@Cash.Proof.epsR ℝ q6 q2298) (@Eq.refl Bool true)
   let q2305 := Cash.Proof.leaf ⟨204800307197952, 0, 0⟩ q527
   let q2306 := Cash.Proof.leaf ⟨0, 409600614395904, 0⟩ q2298
   have q2307 := Cash.Proof.mulL _ _ _ _ _ _ q2303 q2304 (@Cash.Proof.aj ℝ q6 q2305 q2306)
   have q2308 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2302)) q2307
   let q2310 := Cash.Proof.pre (Cash.L.Lg q1476) 1 Cash.Proof.eps
   let q2311 := Cash.Proof.node q724 (Cash.Proof.node q2002 (Cash.Proof.leaf ⟨0, 1, 0⟩ q2310))
   have q2312 := @Cash.Proof.cLeaf ℝ q6 q2001 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q2313 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2310
   have q2314 := Cash.Proof.left0 _ _ _ _ _ q2312 (@Cash.Proof.azl ℝ q6 q2313)
   have q2315 := Cash.Proof.both _ _ _ _ _ _ _ q726 q2314 (@Cash.Proof.azl ℝ q6 q2313)
   have q2316 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1478) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1476) q1484
     (@Cash.Proof.ajs ℝ q6 q2002 q724) q2315
   have q2317 := @Cash.L.weaken ℝ _ q1476 1 3 rfl (Cash.L.refute _ _ q1486)
   have q2318 := @Cash.Proof.cLeaf ℝ q6 q2310 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2319 := Cash.Proof.both _ _ _ _ _ _ _ q2005 q2318 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2320 := Cash.Proof.both _ _ _ _ _ _ _ q2202 q2319 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2322 := fun (q2309 : Cash.L.D q2311 3) => Cash.L.orClash _ _ _ _ q2316 q2317 (Cash.L.negD _ _ _ q2320 q2309)
   have q2323 := @Cash.L.unpackD ℝ q6 q2311 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2322)
   have q2324 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   have q2325 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2001) rfl
   have q2326 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 5120000, 0⟩) (⟨5120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2310) rfl
   have q2327 := Cash.Proof.mulL _ _ _ _ _ _ q2325 q2326 (@Cash.Proof.aj ℝ _ _ _)
   let q2328 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q655
   let q2329 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q2001
   let q2330 := Cash.Proof.leaf ⟨5120000, 0, 0⟩ q2310
   have q2331 := @Cash.Proof.aj ℝ q6 q2328 (Cash.Proof.node q2329 q2330)
   have q2332 := Cash.Proof.heqMul _ _ _ q2323 (Cash.Proof.mulL _ _ _ _ _ _ q2324 q2327 q2331)
   let q2333 := Cash.Proof.node q2305 q2330
   have q2334 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2305 q2330) (@Cash.Proof.aj ℝ q6 q2329 q2333)
   let q2335 := Cash.Proof.node q2329 q2333
   have q2336 := Cash.Proof.left0 _ _ _ _ _ q2334 (@Cash.Proof.aj ℝ q6 q2335 q2306)
   have q2337 := @Cash.Proof.aj ℝ q6 q2328 (Cash.Proof.node q2335 q2306)
   have q2338 := Cash.Proof.hadd _ _ _ _ _ q2308 q2332 (Cash.Proof.right1 _ _ _ _ _ q2336 q2337)
   have q2339 := @Cash.Proof.aLeaf ℝ q6 q655 (⟨0, 2560000, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 7680000, 0⟩) rfl
   let q2340 := Cash.Proof.leaf ⟨0, 7680000, 0⟩ q655
   have q2341 := Cash.Proof.left0 _ _ _ _ _ q2339 (@Cash.Proof.aj ℝ q6 q2340 q2283)
   let q2342 := Cash.Proof.node q2340 q2283
   have q2343 := Cash.Proof.left1 _ _ _ _ _ q2341 (@Cash.Proof.aj ℝ q6 q2286 q2342)
   let q2344 := Cash.Proof.node q2293 q2333
   have q2345 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2293 q2333) (@Cash.Proof.aj ℝ q6 q2329 q2344)
   let q2346 := Cash.Proof.node q2329 q2344
   let q2347 := Cash.Proof.node q2306 q2294
   have q2348 := Cash.Proof.both _ _ _ _ _ _ _ q2345 (@Cash.Proof.ajs ℝ q6 q2294 q2306) (@Cash.Proof.aj ℝ q6 q2346 q2347)
   have q2349 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2286 q2342) (Cash.Proof.node q2346 q2347)
   have q2350 := Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q2297 q2338 (Cash.Proof.both _ _ _ _ _ _ _ q2343 q2348 q2349)
   let q2351 := Cash.Proof.node q2161 q2306
   have q2352 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2161 q2306) (@Cash.Proof.aj ℝ q6 q2174 q2351)
   let q2353 := Cash.Proof.node q2174 q2351
   have q2354 := Cash.Proof.right0 _ _ _ _ _ q2352 (@Cash.Proof.aj ℝ q6 q2353 q2294)
   let q2355 := Cash.Proof.node q2353 q2294
   have q2356 := Cash.Proof.left0 _ _ _ _ _ q2354 (@Cash.Proof.aj ℝ q6 q2355 q2152)
   let q2357 := Cash.Proof.node q2179 q2344
   have q2358 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2179 q2344) (@Cash.Proof.aj ℝ q6 q2329 q2357)
   let q2359 := Cash.Proof.node q2329 q2357
   let q2360 := Cash.Proof.node q2355 q2152
   have q2361 := Cash.Proof.both _ _ _ _ _ _ _ q2358 q2356 (@Cash.Proof.aj ℝ q6 q2359 q2360)
   let q2362 := Cash.Proof.node q2160 q2283
   have q2363 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2160 q2283) (@Cash.Proof.aj ℝ q6 q2340 q2362)
   let q2364 := Cash.Proof.node q2340 q2362
   have q2365 := Cash.Proof.right1 _ _ _ _ _ q2363 (@Cash.Proof.aj ℝ q6 q2286 q2364)
   have q2366 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2286 q2364) (Cash.Proof.node q2359 q2360)
   have q2367 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2183 q2350 (Cash.Proof.both _ _ _ _ _ _ _ q2365 q2361 q2366)
   have q2368 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨0, 800000000, 0⟩) (⟨0, 28800000000, 0⟩) (⟨0, 29600000000, 0⟩) rfl
   let q2369 := Cash.Proof.node q2029 q2160
   have q2370 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2029 q2160) (@Cash.Proof.aj ℝ q6 q2106 q2369)
   let q2371 := Cash.Proof.node q2106 q2369
   let q2372 := Cash.Proof.leaf ⟨0, 29600000000, 0⟩ q13
   have q2373 := Cash.Proof.both _ _ _ _ _ _ _ q2370 q2368 (@Cash.Proof.aj ℝ q6 q2371 q2372)
   let q2374 := Cash.Proof.node q2083 q2340
   let q2375 := Cash.Proof.node q2371 q2372
   have q2376 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2083 q2340) q2373 (@Cash.Proof.aj ℝ q6 q2374 q2375)
   have q2377 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2286 q2130) (Cash.Proof.node q2374 q2375)
   have q2378 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2130 q2286) q2376 q2377
   have q2379 := @Cash.Proof.cLeaf ℝ q6 q2001 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
   have q2380 := @Cash.Proof.left1 ℝ _ q1993 q2016 q2329 Cash.Proof.z q1993 q2379 (@Cash.Proof.azr ℝ q6 q1993)
   let q2381 := Cash.Proof.node q1993 q2134
   have q2382 := @Cash.Proof.left0 ℝ _ q2133 q2134 q2329 q1993 q2381 q2380 (@Cash.Proof.aj ℝ q6 q1993 q2134)
   have q2383 := Cash.Proof.left1 _ _ _ _ _ q2382 (@Cash.Proof.aj ℝ q6 q2136 q2381)
   let q2384 := Cash.Proof.node q2136 q2381
   have q2385 := Cash.Proof.left0 _ _ _ _ _ q2383 (@Cash.Proof.aj ℝ q6 q2384 q2116)
   have q2386 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2384 q2116) q2357
   let q2387 := Cash.Proof.node q1994 q2252
   have q2388 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q1994 q2252) (@Cash.Proof.aj ℝ q6 q2387 q2291)
   let q2389 := Cash.Proof.node q2387 q2291
   have q2390 := Cash.Proof.right1 _ _ _ _ _ q2388 (@Cash.Proof.aj ℝ q6 q2353 q2389)
   have q2391 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2353 q2389) q2152
   have q2392 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q2385 q2386) (Cash.Proof.right0 _ _ _ _ _ q2390 q2391) (@Cash.Proof.aj ℝ _ _ _)
   have q2393 := Cash.Proof.both _ _ _ _ _ _ _ q2378 q2392 (@Cash.Proof.aj ℝ _ _ _)
   let q2396 := Cash.Proof.node (Cash.Proof.node q531 q257) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2164)
   have q2397 := @Cash.Proof.cLeaf ℝ q6 q530 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2398 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ q530) q250 q531 q257 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2397 q258 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2399 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2164)
   have q2400 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q274) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q272) q360 (@Cash.Proof.aj ℝ q6 q531 q257)
     (Cash.Proof.left0 _ _ _ _ _ q2398 q2399)
   have q2401 := @Cash.L.weaken ℝ _ q272 1 3 rfl (Cash.L.refute _ _ q362)
   have q2402 := @Cash.Proof.cLeaf ℝ q6 q2164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2403 := @Cash.Proof.cLeaf ℝ q6 q530 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2404 := @Cash.Proof.both ℝ _ q531 q257 (Cash.Proof.leaf ⟨0, 1, 0⟩ q530) q250 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2403 q1332 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2405 := Cash.Proof.both _ _ _ _ _ _ _ q2404 q2402 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2407 := fun (q2395 : Cash.L.D q2396 3) => Cash.L.orClash _ _ _ _ q2400 q2401 (Cash.L.negD _ _ _ q2405 q2395)
   have q2408 := @Cash.L.unpackD ℝ q6 q2396 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2407)
   have q2409 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 102400153598976, 0⟩) (⟨102400153598976, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2164) rfl
   have q2410 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400153598976, 0⟩) (⟨0, 102400153598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q530) rfl
   have q2411 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 102400153598976, 0⟩) (⟨0, 102400153598976, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   let q2412 := Cash.Proof.leaf ⟨0, 102400153598976, 0⟩ q530
   let q2413 := Cash.Proof.leaf ⟨0, 102400153598976, 0⟩ q249
   have q2414 := Cash.Proof.mulL _ _ _ _ _ _ q2410 q2411 (@Cash.Proof.aj ℝ q6 q2412 q2413)
   let q2415 := Cash.Proof.leaf ⟨102400153598976, 0, 0⟩ q2164
   have q2416 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2412 q2413) q2415
   have q2417 := Cash.Proof.heqMul _ _ _ q2408 (Cash.Proof.mulL _ _ _ _ _ _ q2414 q2409 q2416)
   have q2418 := @Cash.Proof.aLeaf ℝ q6 q678 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2419 := @Cash.Proof.cLeaf ℝ q6 q678 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2420 := @Cash.Proof.left1 ℝ _ q1218 (Cash.Proof.leaf ⟨0, 2, 0⟩ q678) (Cash.Proof.leaf ⟨2, 0, 0⟩ q678) Cash.Proof.z q1218 q2419 (@Cash.Proof.azr ℝ q6 q1218)
   have q2421 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q61) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q59) q87 q2418 q2420
   have q2422 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10000, 0⟩) (⟨0, 10000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1217) rfl
   have q2423 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨0, 10000, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q678) rfl
   let q2424 := Cash.Proof.leaf ⟨0, 10000, 0⟩ q1217
   let q2425 := Cash.Proof.leaf ⟨20000, 0, 0⟩ q678
   have q2426 := Cash.Proof.mulL _ _ _ _ _ _ q2422 q2423 (@Cash.Proof.aj ℝ q6 q2424 q2425)
   have q2427 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2421)) q2426
   have q2428 := @Cash.Proof.aLeaf ℝ q6 q1407 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2429 := @Cash.Proof.cLeaf ℝ q6 q1407 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2430 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2298)
   have q2431 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q280) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q278) q348 q2428 (Cash.Proof.left0 _ _ _ _ _ q2429 q2430)
   have q2432 := @Cash.Proof.cLeaf ℝ q6 q2298 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2433 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1407) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2298) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1407) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2298) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2429 q2432
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2434 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1407) rfl
   have q2435 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2298) rfl
   let q2436 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2298
   have q2437 := Cash.Proof.mulL _ _ _ _ _ _ q2434 q2435 (@Cash.Proof.aj ℝ q6 q1408 q2436)
   have q2438 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2437 (Cash.L.negD _ _ 4 q2433 (Cash.L.packD _ _ q2431))
   have q2439 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1408 q2436) Cash.Proof.Kind.eq q2438
   have q2440 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 819201228791808, 0⟩) (⟨0, 819201228791808, 0⟩) (@Cash.Proof.epsR ℝ q6 q1407) rfl
   have q2441 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 819201228791808, 0⟩) (⟨409600614395904, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2298) rfl
   let q2442 := Cash.Proof.leaf ⟨0, 819201228791808, 0⟩ q1407
   let q2443 := Cash.Proof.leaf ⟨409600614395904, 0, 0⟩ q2298
   have q2444 := Cash.Proof.mulL _ _ _ _ _ _ q2440 q2441 (@Cash.Proof.aj ℝ q6 q2442 q2443)
   have q2445 := @Cash.Proof.hpos ℝ q6 (⟨50000000, 0, 34657358⟩) rfl
   have q2446 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨0, 34657359, 49999999⟩) (⟨34657359, 0, 49999999⟩) rfl
   have q2447 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q2448 := Cash.L.log2Lower _ _ q214 (Cash.Proof.left0 _ _ _ _ _ q2446 q2447)
   have q2449 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2450 := Cash.Proof.both _ _ _ _ _ _ _ q2446 q2449 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2451 := Cash.Proof.mLeaf _ _ _ (⟨34657359, 0, 49999999⟩) (⟨50000000, 0, 34657358⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q2452 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨50000000, 0, 34657358⟩) (⟨0, 50000000, 34657358⟩) q219 rfl
   have q2453 := Cash.Proof.mulL _ _ _ _ _ _ q2451 q2452 (@Cash.Proof.aj ℝ _ _ _)
   have q2454 := Cash.L.posScaleD _ _ _ 2 q2445 q2453 (Cash.L.negD _ _ 1 q2450 (Cash.L.packD _ _ q2448))
   have q2455 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 50000000, 34657358⟩) (⟨50000000, 0, 34657358⟩) rfl
   have q2456 := Cash.Proof.both _ _ _ _ _ _ _ q316 q2455 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2457 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨50000000, 0, 34657358⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf
     ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))) Cash.Proof.Kind.gt (Cash.L.negD _ _ _ q2456 q2454)
   have q2458 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨42750533624899993343776673363961, 0, 4464249⟩) (⟨0, 42750533624899993343776673363961, 4464249⟩) (@Cash.Proof.epsL ℝ q6 Cash.Proof.eps) rfl
   have q2459 := Cash.Proof.mLeaf _ _ _ (⟨50000000, 0, 34657358⟩) (⟨42750533624899993343776673363961, 0, 4464249⟩) (⟨246703931623295320014295800000, 0, 17856⟩) q219 rfl
   have q2460 := Cash.Proof.mulL _ _ _ _ _ _ q2458 q2459 (@Cash.Proof.aj ℝ _ _ _)
   have q2461 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ (Cash.Proof.heqMul _ _ _ q2439 q2444) (Cash.Proof.hmul _ _ _ _ _ q2457 q224 q2460) (@Cash.Proof.both ℝ _ q2442 q2443 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q2442 _)
     (@Cash.Proof.aj ℝ _ q2443 _) (@Cash.Proof.aj ℝ _ _ _))
   have q2462 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2427 q2461 (@Cash.Proof.both ℝ _ q2424 q2425 _ _ _ _ _ (@Cash.Proof.right1 ℝ _ _ q2442 q2424 _ _ (@Cash.Proof.aj ℝ _ q2424 q2442) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ q2425 _) (@Cash.Proof.aj ℝ _ _ _))
   have q2463 := @Cash.Proof.ajs ℝ q6 q2412 (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps)
   let q2464 := Cash.Proof.node q2413 q2424
   have q2465 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2413 q2424) (@Cash.Proof.aj ℝ q6 q2464 q2442)
   let q2466 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2412
   let q2467 := Cash.Proof.node q2464 q2442
   have q2468 := Cash.Proof.both _ _ _ _ _ _ _ q2463 q2465 (@Cash.Proof.aj ℝ q6 q2466 q2467)
   let q2469 := Cash.Proof.node q2443 (Cash.Proof.leaf ⟨246703931623295320014295800000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   let q2470 := Cash.Proof.node q2415 q2469
   have q2471 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2415 q2469) (@Cash.Proof.aj ℝ q6 q2425 q2470)
   have q2472 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2466 q2467) (Cash.Proof.node q2425 q2470)
   have q2473 := Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q2417 q2462 (Cash.Proof.both _ _ _ _ _ _ _ q2468 q2471 q2472)
   let q2474 := Cash.Proof.pre (Cash.L.Lg q21) 1 Cash.Proof.eps
   have q2475 := @Cash.Proof.aLeaf ℝ q6 q2474 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2476 := @Cash.Proof.cLeaf ℝ q6 q2474 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2477 := @Cash.Proof.azr ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q228)
   have q2478 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q19) q189 q2475 (Cash.Proof.left1 _ _ _ _ _ q2476 q2477)
   have q2479 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨4, 0, 0⟩) (⟨4, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q228) rfl
   have q2480 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨4, 0, 0⟩) (⟨0, 8, 0⟩) (@Cash.Proof.epsR ℝ q6 q2474) (@Eq.refl Bool true)
   let q2481 := Cash.Proof.leaf ⟨4, 0, 0⟩ q228
   let q2482 := Cash.Proof.leaf ⟨0, 8, 0⟩ q2474
   have q2483 := Cash.Proof.mulL _ _ _ _ _ _ q2479 q2480 (@Cash.Proof.aj ℝ q6 q2481 q2482)
   have q2484 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2478)) q2483
   let q2485 := Cash.Proof.pre (Cash.L.Lg q748) 1 Cash.Proof.eps
   have q2486 := @Cash.Proof.aLeaf ℝ q6 q2485 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2487 := @Cash.Proof.cLeaf ℝ q6 q2485 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2488 := @Cash.Proof.left1 ℝ _ q1975 (Cash.Proof.leaf ⟨0, 2, 0⟩ q2485) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2485) Cash.Proof.z q1975 q2487 (@Cash.Proof.azr ℝ q6 q1975)
   have q2489 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q748) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q746) q778 q2486 q2488
   have q2490 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨800000000, 0, 0⟩) (⟨800000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1974) rfl
   have q2491 := Cash.Proof.mLeaf _ _ _ (⟨0, 2, 0⟩) (⟨800000000, 0, 0⟩) (⟨0, 1600000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2485) (@Eq.refl Bool true)
   let q2492 := Cash.Proof.leaf ⟨800000000, 0, 0⟩ q1974
   let q2493 := Cash.Proof.leaf ⟨0, 1600000000, 0⟩ q2485
   have q2494 := Cash.Proof.mulL _ _ _ _ _ _ q2490 q2491 (@Cash.Proof.aj ℝ q6 q2492 q2493)
   have q2495 := Cash.Proof.heqMul _ _ _ (Cash.L.unpackD _ _ (Cash.L.packD _ _ q2489)) q2494
   have q2496 := @Cash.Proof.aLeaf ℝ q6 q1958 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2497 := @Cash.Proof.cLeaf ℝ q6 q1958 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   let q2498 := Cash.Proof.pre (Cash.L.Lg q1467) 1 Cash.Proof.eps
   let q2499 := Cash.Proof.leaf ⟨1, 0, 0⟩ q2498
   have q2500 := Cash.Proof.left0 _ _ _ _ _ q2497 (@Cash.Proof.azl ℝ q6 q2499)
   have q2501 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1469) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1467) q1504 q2496 q2500
   have q2502 := @Cash.Proof.cLeaf ℝ q6 q2498 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2503 := Cash.Proof.both _ _ _ _ _ _ _ q2497 q2502 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2504 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1958) rfl
   have q2505 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2498) rfl
   have q2506 := Cash.Proof.mulL _ _ _ _ _ _ q2504 q2505 (@Cash.Proof.aj ℝ _ q1959 _)
   have q2507 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2506 (Cash.L.negD _ _ 4 q2503 (Cash.L.packD _ _ q2501))
   have q2508 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1959 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2498)) Cash.Proof.Kind.eq q2507
   have q2509 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 320000, 0⟩) (⟨0, 320000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1958) rfl
   have q2510 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 320000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2498) rfl
   have q2511 := Cash.Proof.mulL _ _ _ _ _ _ q2509 q2510 (@Cash.Proof.aj ℝ _ _ _)
   have q2512 := Cash.Proof.hadd _ _ _ _ _ q2495 (Cash.Proof.heqMul _ _ _ q2508 q2511) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left0 ℝ _ q2492 q2493 _ _ _ (@Cash.Proof.aj ℝ _ q2492 _) (@Cash.Proof.aj ℝ _ _ q2493))
     (@Cash.Proof.aj ℝ _ _ _))
   have q2513 := @Cash.Proof.aLeaf ℝ q6 q402 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2514 := @Cash.Proof.cLeaf ℝ q6 q402 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2515 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2244)
   have q2516 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q396) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1462) q1516 q2513 (Cash.Proof.left0 _ _ _ _ _ q2514 q2515)
   have q2517 := @Cash.Proof.cLeaf ℝ q6 q2244 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2518 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q402) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2244) (Cash.Proof.leaf ⟨2, 0, 0⟩ q402) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2244) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2514 q2517
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2519 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q402) rfl
   have q2520 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2244) rfl
   let q2521 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2244
   have q2522 := Cash.Proof.mulL _ _ _ _ _ _ q2519 q2520 (@Cash.Proof.aj ℝ q6 q403 q2521)
   have q2523 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2522 (Cash.L.negD _ _ 4 q2518 (Cash.L.packD _ _ q2516))
   have q2524 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q403 q2521) Cash.Proof.Kind.eq q2523
   have q2525 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40000, 0⟩) (⟨0, 40000, 0⟩) (@Cash.Proof.epsR ℝ q6 q402) rfl
   have q2526 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40000, 0⟩) (⟨20000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2244) rfl
   let q2527 := Cash.Proof.leaf ⟨0, 40000, 0⟩ q402
   let q2528 := Cash.Proof.leaf ⟨20000, 0, 0⟩ q2244
   have q2529 := Cash.Proof.mulL _ _ _ _ _ _ q2525 q2526 (@Cash.Proof.aj ℝ q6 q2527 q2528)
   have q2530 := @Cash.Proof.aLeaf ℝ q6 q540 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2531 := @Cash.Proof.cLeaf ℝ q6 q540 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2532 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1017)
   have q2533 := Cash.L.sqLinked _ _ _ _ _ _ q990 (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q68) q71 q2530 (Cash.Proof.left0 _ _ _ _ _ q2531 q2532)
   have q2534 := @Cash.Proof.cLeaf ℝ q6 q1017 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2535 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q540) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1017) (Cash.Proof.leaf ⟨2, 0, 0⟩ q540) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1017) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2531 q2534
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2536 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q540) rfl
   have q2537 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1017) rfl
   let q2538 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1017
   have q2539 := Cash.Proof.mulL _ _ _ _ _ _ q2536 q2537 (@Cash.Proof.aj ℝ q6 q548 q2538)
   have q2540 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2539 (Cash.L.negD _ _ 4 q2535 (Cash.L.packD _ _ q2533))
   have q2541 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q548 q2538) Cash.Proof.Kind.eq q2540
   have q2542 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨120000, 0, 0⟩) (⟨120000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q540) rfl
   have q2543 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨120000, 0, 0⟩) (⟨0, 60000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1017) rfl
   let q2544 := Cash.Proof.leaf ⟨120000, 0, 0⟩ q540
   let q2545 := Cash.Proof.leaf ⟨0, 60000, 0⟩ q1017
   have q2546 := Cash.Proof.mulL _ _ _ _ _ _ q2542 q2543 (@Cash.Proof.aj ℝ q6 q2544 q2545)
   have q2547 := @Cash.Proof.aLeaf ℝ q6 q1755 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2548 := @Cash.Proof.cLeaf ℝ q6 q1755 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2549 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1755) q1568 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1755) Cash.Proof.z q1568 q2548 (@Cash.Proof.azl ℝ q6 q1568)
   have q2550 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q41) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q39) q164 q2547 q2549
   have q2551 := @Cash.Proof.cLeaf ℝ q6 q1566 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2552 := Cash.Proof.both _ _ _ _ _ _ _ q2548 q2551 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2553 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1755) rfl
   have q2554 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1566) rfl
   let q2555 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1566
   have q2556 := Cash.Proof.mulL _ _ _ _ _ _ q2553 q2554 (@Cash.Proof.aj ℝ q6 q1756 q2555)
   have q2557 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2556 (Cash.L.negD _ _ 4 q2552 (Cash.L.packD _ _ q2550))
   have q2558 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1756 q2555) Cash.Proof.Kind.eq q2557
   have q2559 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 1024, 0⟩) (⟨0, 1024, 0⟩) (@Cash.Proof.epsR ℝ q6 q1755) rfl
   have q2560 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 1024, 0⟩) (⟨512, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1566) rfl
   let q2561 := Cash.Proof.leaf ⟨0, 1024, 0⟩ q1755
   let q2562 := Cash.Proof.leaf ⟨512, 0, 0⟩ q1566
   have q2563 := Cash.Proof.mulL _ _ _ _ _ _ q2559 q2560 (@Cash.Proof.aj ℝ q6 q2561 q2562)
   have q2564 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2541 q2546) (Cash.Proof.heqMul _ _ _ q2558 q2563) (@Cash.Proof.right0 ℝ _ q2561 q2562 _ _ _ (@Cash.Proof.aj ℝ _ _ q2561) (@Cash.Proof.aj ℝ _ _ q2562))
   have q2565 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2524 q2529) q2564 (@Cash.Proof.both ℝ _ q2527 q2528 _ q2562 _ _ _ (@Cash.Proof.right0 ℝ _ _ q2561 q2527 _ _ (@Cash.Proof.aj ℝ _ q2527 _)
     (@Cash.Proof.aj ℝ _ _ q2561)) (@Cash.Proof.aj ℝ _ q2528 q2562) (@Cash.Proof.aj ℝ _ _ _))
   let q2566 := Cash.Proof.node q2492 (Cash.Proof.leaf ⟨160000, 0, 0⟩ q2498)
   let q2567 := Cash.Proof.node q2528 q2562
   let q2568 := Cash.Proof.node q2566 q2567
   have q2569 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2566 q2567) (@Cash.Proof.aj ℝ q6 q2568 q2493)
   let q2570 := Cash.Proof.leaf ⟨0, 320000, 0⟩ q1958
   let q2571 := Cash.Proof.node q2568 q2493
   have q2572 := Cash.Proof.left1 _ _ _ _ _ q2569 (@Cash.Proof.aj ℝ q6 q2570 q2571)
   let q2573 := Cash.Proof.node q2527 (Cash.Proof.node q2544 q2545)
   have q2574 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2573 q2561) (Cash.Proof.node q2570 q2571)
   have q2575 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2512 q2565 (Cash.Proof.right1 _ _ _ _ _ q2572 q2574)
   have q2576 := @Cash.Proof.aLeaf ℝ q6 q2310 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2577 := @Cash.Proof.cLeaf ℝ q6 q2310 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2578 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2310) q2194 (Cash.Proof.leaf ⟨2, 0, 0⟩ q2310) Cash.Proof.z q2194 q2577 (@Cash.Proof.azl ℝ q6 q2194)
   have q2579 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1476) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1474) q1488 q2576 q2578
   have q2580 := Cash.Proof.both _ _ _ _ _ _ _ q2577 q2204 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2581 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2310) rfl
   have q2582 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2193) rfl
   have q2583 := Cash.Proof.mulL _ _ _ _ _ _ q2581 q2582 (@Cash.Proof.aj ℝ _ q2313 _)
   have q2584 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2583 (Cash.L.negD _ _ 4 q2580 (Cash.L.packD _ _ q2579))
   have q2585 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2313 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2193)) Cash.Proof.Kind.eq q2584
   have q2586 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 5120000, 0⟩) (⟨0, 5120000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2310) rfl
   have q2587 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 5120000, 0⟩) (⟨2560000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2193) rfl
   have q2588 := Cash.Proof.mulL _ _ _ _ _ _ q2586 q2587 (@Cash.Proof.aj ℝ _ _ _)
   have q2589 := @Cash.Proof.aLeaf ℝ q6 q1775 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2590 := @Cash.Proof.cLeaf ℝ q6 q1775 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2591 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1775) q2258 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1775) Cash.Proof.z q2258 q2590 (@Cash.Proof.azl ℝ q6 q2258)
   have q2592 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q754) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q752) q766 q2589 q2591
   have q2593 := Cash.Proof.both _ _ _ _ _ _ _ q2590 q2267 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2594 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1775) rfl
   have q2595 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2257) rfl
   have q2596 := Cash.Proof.mulL _ _ _ _ _ _ q2594 q2595 (@Cash.Proof.aj ℝ _ q1780 _)
   have q2597 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2596 (Cash.L.negD _ _ 4 q2593 (Cash.L.packD _ _ q2592))
   have q2598 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1780 (Cash.Proof.leaf ⟨0, 1, 1⟩ q2257)) Cash.Proof.Kind.eq q2597
   have q2599 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6400000000, 0⟩) (⟨0, 6400000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1775) rfl
   have q2600 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6400000000, 0⟩) (⟨3200000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2257) rfl
   have q2601 := Cash.Proof.mulL _ _ _ _ _ _ q2599 q2600 (@Cash.Proof.aj ℝ _ _ _)
   have q2602 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2585 q2588) (Cash.Proof.heqMul _ _ _ q2598 q2601) (@Cash.Proof.right1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q2603 := Cash.Proof.leaf ⟨0, 6400000000, 0⟩ q1775
   let q2604 := Cash.Proof.node q2561 q2603
   have q2605 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2561 q2603) (@Cash.Proof.aj ℝ q6 q2573 q2604)
   let q2606 := Cash.Proof.leaf ⟨0, 5120000, 0⟩ q2310
   let q2607 := Cash.Proof.node (Cash.Proof.leaf ⟨2560000, 0, 0⟩ q2193) (Cash.Proof.leaf ⟨3200000000, 0, 0⟩ q2257)
   let q2608 := Cash.Proof.node q2568 q2607
   have q2609 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2568 q2607) (@Cash.Proof.aj ℝ q6 q2608 q2493)
   let q2610 := Cash.Proof.node q2570 q2606
   let q2611 := Cash.Proof.node q2608 q2493
   have q2612 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2570 q2606) q2609 (@Cash.Proof.aj ℝ q6 q2610 q2611)
   let q2613 := Cash.Proof.node q2573 q2604
   have q2614 := @Cash.Proof.aj ℝ q6 q2613 (Cash.Proof.node q2610 q2611)
   have q2615 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2575 q2602 (Cash.Proof.both _ _ _ _ _ _ _ q2605 q2612 q2614)
   let q2616 := Cash.Proof.node q2481 q2608
   let q2617 := Cash.Proof.node q2493 q2482
   have q2618 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2481 q2608) (@Cash.Proof.ajs ℝ q6 q2482 q2493) (@Cash.Proof.aj ℝ q6 q2616 q2617)
   let q2619 := Cash.Proof.node q2616 q2617
   have q2620 := Cash.Proof.right1 _ _ _ _ _ q2618 (@Cash.Proof.aj ℝ q6 q2610 q2619)
   have q2621 := @Cash.Proof.aj ℝ q6 q2613 (Cash.Proof.node q2610 q2619)
   have q2622 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2484 q2615 (Cash.Proof.right1 _ _ _ _ _ q2620 q2621)
   have q2623 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2527
   let q2624 := Cash.Proof.node q2412 q2544
   have q2625 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2412 q2544) (@Cash.Proof.aj ℝ q6 q2624 q2545)
   let q2626 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2527
   let q2627 := Cash.Proof.node q2624 q2545
   have q2628 := Cash.Proof.both _ _ _ _ _ _ _ q2623 q2625 (@Cash.Proof.aj ℝ q6 q2626 q2627)
   let q2629 := Cash.Proof.node q2442 q2604
   have q2630 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2442 q2604) (@Cash.Proof.aj ℝ q6 q2464 q2629)
   let q2631 := Cash.Proof.node q2626 q2627
   let q2632 := Cash.Proof.node q2464 q2629
   have q2633 := Cash.Proof.both _ _ _ _ _ _ _ q2628 q2630 (@Cash.Proof.aj ℝ q6 q2631 q2632)
   let q2634 := Cash.Proof.node q2425 q2606
   have q2635 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2425 q2606) (@Cash.Proof.aj ℝ q6 q2570 q2634)
   let q2636 := Cash.Proof.node q2470 q2616
   have q2637 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2470 q2616) (@Cash.Proof.aj ℝ q6 q2636 q2617)
   let q2638 := Cash.Proof.node q2570 q2634
   let q2639 := Cash.Proof.node q2636 q2617
   have q2640 := Cash.Proof.both _ _ _ _ _ _ _ q2635 q2637 (@Cash.Proof.aj ℝ q6 q2638 q2639)
   have q2641 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2631 q2632) (Cash.Proof.node q2638 q2639)
   have q2642 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q2473 q2622 (Cash.Proof.both _ _ _ _ _ _ _ q2633 q2640 q2641)
   have q2643 := @Cash.Proof.aLeaf ℝ q6 q1562 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2644 := @Cash.Proof.cLeaf ℝ q6 q1562 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2645 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1562) q1621 (Cash.Proof.leaf ⟨2, 0, 0⟩ q1562) Cash.Proof.z q1621 q2644 (@Cash.Proof.azl ℝ q6 q1621)
   have q2646 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q37) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q35) q169 q2643 q2645
   have q2647 := @Cash.Proof.cLeaf ℝ q6 q1619 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2648 := Cash.Proof.both _ _ _ _ _ _ _ q2644 q2647 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2649 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1562) rfl
   have q2650 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1619) rfl
   let q2651 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1619
   have q2652 := Cash.Proof.mulL _ _ _ _ _ _ q2649 q2650 (@Cash.Proof.aj ℝ q6 q1563 q2651)
   have q2653 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2652 (Cash.L.negD _ _ 4 q2648 (Cash.L.packD _ _ q2646))
   have q2654 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1563 q2651) Cash.Proof.Kind.eq q2653
   have q2655 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 512, 0⟩) (⟨0, 512, 0⟩) (@Cash.Proof.epsR ℝ q6 q1562) rfl
   have q2656 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 512, 0⟩) (⟨256, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1619) rfl
   let q2657 := Cash.Proof.leaf ⟨0, 512, 0⟩ q1562
   let q2658 := Cash.Proof.leaf ⟨256, 0, 0⟩ q1619
   have q2659 := Cash.Proof.mulL _ _ _ _ _ _ q2655 q2656 (@Cash.Proof.aj ℝ q6 q2657 q2658)
   have q2660 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2661 := @Cash.Proof.cLeaf ℝ q6 q249 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2662 := @Cash.Proof.left0 ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q249) q1168 (Cash.Proof.leaf ⟨2, 0, 0⟩ q249) Cash.Proof.z q1168 q2661 (@Cash.Proof.azl ℝ q6 q1168)
   have q2663 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q286) q332 q2660 q2662
   have q2664 := @Cash.Proof.cLeaf ℝ q6 q1166 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2665 := Cash.Proof.both _ _ _ _ _ _ _ q2661 q2664 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2666 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q2667 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1166) rfl
   have q2668 := Cash.Proof.mulL _ _ _ _ _ _ q2666 q2667 (@Cash.Proof.aj ℝ _ q257 _)
   have q2669 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2668 (Cash.L.negD _ _ 4 q2665 (Cash.L.packD _ _ q2663))
   have q2670 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q257 (Cash.Proof.leaf ⟨0, 1, 1⟩ q1166)) Cash.Proof.Kind.eq q2669
   have q2671 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 6553609830334464, 0⟩) (⟨0, 6553609830334464, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q2672 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 6553609830334464, 0⟩) (⟨3276804915167232, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1166) rfl
   have q2673 := Cash.Proof.mulL _ _ _ _ _ _ q2671 q2672 (@Cash.Proof.aj ℝ _ _ _)
   have q2674 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2654 q2659) (Cash.Proof.heqMul _ _ _ q2670 q2673) (@Cash.Proof.both ℝ _ q2657 q2658 _ _ _ _ _ (@Cash.Proof.ajs ℝ _ q2657 _) (@Cash.Proof.aj ℝ _ q2658 _)
     (@Cash.Proof.aj ℝ _ _ _))
   have q2675 := @Cash.Proof.aLeaf ℝ q6 q1973 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2676 := @Cash.Proof.cLeaf ℝ q6 q1973 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2677 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2144)
   have q2678 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q744) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q742) q786 q2675 (Cash.Proof.left0 _ _ _ _ _ q2676 q2677)
   have q2679 := @Cash.Proof.cLeaf ℝ q6 q2144 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2680 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q1973) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2144) (Cash.Proof.leaf ⟨2, 0, 0⟩ q1973) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2144) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2676 q2679
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2681 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1973) rfl
   have q2682 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2144) rfl
   let q2683 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2144
   have q2684 := Cash.Proof.mulL _ _ _ _ _ _ q2681 q2682 (@Cash.Proof.aj ℝ q6 q1978 q2683)
   have q2685 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2684 (Cash.L.negD _ _ 4 q2680 (Cash.L.packD _ _ q2678))
   have q2686 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q1978 q2683) Cash.Proof.Kind.eq q2685
   have q2687 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 800000000, 0⟩) (⟨0, 800000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q1973) rfl
   have q2688 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 800000000, 0⟩) (⟨400000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2144) rfl
   let q2689 := Cash.Proof.leaf ⟨0, 800000000, 0⟩ q1973
   let q2690 := Cash.Proof.leaf ⟨400000000, 0, 0⟩ q2144
   have q2691 := Cash.Proof.mulL _ _ _ _ _ _ q2687 q2688 (@Cash.Proof.aj ℝ q6 q2689 q2690)
   have q2692 := Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2674 (Cash.Proof.heqMul _ _ _ q2686 q2691) (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.right1 ℝ _ q2689 q2690 _ _ _ (@Cash.Proof.aj ℝ _ _ q2690) (@Cash.Proof.aj ℝ _ q2689 _))
     (@Cash.Proof.aj ℝ _ _ _))
   let q2694 := Cash.Proof.node q724 (Cash.Proof.node q2499 (Cash.Proof.leaf ⟨0, 1, 0⟩ q933))
   have q2695 := @Cash.Proof.cLeaf ℝ q6 q2498 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2696 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q933)
   have q2697 := Cash.Proof.both _ _ _ _ _ _ _ q726 (Cash.Proof.left0 _ _ _ _ _ q2695 q2696) q2696
   have q2698 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1467) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q651) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q930) q1508
     (@Cash.Proof.ajs ℝ q6 q2499 q724) q2697
   have q2699 := @Cash.L.weaken ℝ _ q930 1 3 rfl (Cash.L.refute _ _ q1510)
   have q2700 := @Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2701 := @Cash.Proof.both ℝ _ q2499 (Cash.Proof.leaf ⟨0, 1, 0⟩ q933) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2498) (Cash.Proof.leaf ⟨1, 0, 0⟩ q933) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2502 q2700 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2702 := Cash.Proof.both _ _ _ _ _ _ _ q2202 q2701 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2704 := fun (q2693 : Cash.L.D q2694 3) => Cash.L.orClash _ _ _ _ q2698 q2699 (Cash.L.negD _ _ _ q2702 q2693)
   have q2705 := @Cash.L.unpackD ℝ q6 q2694 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2704)
   have q2706 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q655) rfl
   have q2707 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 160000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2498) rfl
   have q2708 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q933) rfl
   let q2709 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q2498
   let q2710 := Cash.Proof.leaf ⟨160000, 0, 0⟩ q933
   have q2711 := Cash.Proof.mulL _ _ _ _ _ _ q2707 q2708 (@Cash.Proof.aj ℝ q6 q2709 q2710)
   let q2712 := Cash.Proof.leaf ⟨0, 160000, 0⟩ q655
   have q2713 := @Cash.Proof.aj ℝ q6 q2712 (Cash.Proof.node q2709 q2710)
   have q2714 := Cash.Proof.heqMul _ _ _ q2705 (Cash.Proof.mulL _ _ _ _ _ _ q2706 q2711 q2713)
   have q2715 := @Cash.Proof.aLeaf ℝ q6 q2256 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2716 := @Cash.Proof.cLeaf ℝ q6 q2256 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2717 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2485)
   have q2718 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q750) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q748) q774 q2715 (Cash.Proof.left0 _ _ _ _ _ q2716 q2717)
   have q2719 := @Cash.Proof.cLeaf ℝ q6 q2485 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2720 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2256) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2485) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2256) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2485) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2716 q2719
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2721 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2256) rfl
   have q2722 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2485) rfl
   let q2723 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2485
   have q2724 := Cash.Proof.mulL _ _ _ _ _ _ q2721 q2722 (@Cash.Proof.aj ℝ q6 q2261 q2723)
   have q2725 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2724 (Cash.L.negD _ _ 4 q2720 (Cash.L.packD _ _ q2718))
   have q2726 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2261 q2723) Cash.Proof.Kind.eq q2725
   have q2727 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 3200000000, 0⟩) (⟨0, 3200000000, 0⟩) (@Cash.Proof.epsR ℝ q6 q2256) rfl
   have q2728 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 3200000000, 0⟩) (⟨1600000000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2485) rfl
   let q2729 := Cash.Proof.leaf ⟨0, 3200000000, 0⟩ q2256
   let q2730 := Cash.Proof.leaf ⟨1600000000, 0, 0⟩ q2485
   have q2731 := Cash.Proof.mulL _ _ _ _ _ _ q2727 q2728 (@Cash.Proof.aj ℝ q6 q2729 q2730)
   have q2732 := @Cash.Proof.aLeaf ℝ q6 q2087 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2733 := @Cash.Proof.cLeaf ℝ q6 q2087 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2734 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q2474)
   have q2735 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q23) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q21) q187 q2732 (Cash.Proof.left0 _ _ _ _ _ q2733 q2734)
   have q2736 := @Cash.Proof.cLeaf ℝ q6 q2474 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2737 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q2087) (Cash.Proof.leaf ⟨1, 0, 0⟩ q2474) (Cash.Proof.leaf ⟨2, 0, 0⟩ q2087) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2474) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2733 q2736
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2738 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2087) rfl
   have q2739 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q2474) rfl
   let q2740 := Cash.Proof.leaf ⟨0, 1, 1⟩ q2474
   have q2741 := Cash.Proof.mulL _ _ _ _ _ _ q2738 q2739 (@Cash.Proof.aj ℝ q6 q2090 q2740)
   have q2742 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2741 (Cash.L.negD _ _ 4 q2737 (Cash.L.packD _ _ q2735))
   have q2743 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q2090 q2740) Cash.Proof.Kind.eq q2742
   have q2744 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsR ℝ q6 q2087) rfl
   have q2745 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 16, 0⟩) (⟨8, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q2474) rfl
   let q2746 := Cash.Proof.leaf ⟨0, 16, 0⟩ q2087
   let q2747 := Cash.Proof.leaf ⟨8, 0, 0⟩ q2474
   have q2748 := Cash.Proof.mulL _ _ _ _ _ _ q2744 q2745 (@Cash.Proof.aj ℝ q6 q2746 q2747)
   have q2749 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2726 q2731) (Cash.Proof.heqMul _ _ _ q2743 q2748) (@Cash.Proof.both ℝ _ q2729 q2730 q2746 q2747 _ _ _ (@Cash.Proof.ajs ℝ _ q2729 q2746) (@Cash.Proof.aj ℝ _ q2730 q2747)
     (@Cash.Proof.aj ℝ _ _ _))
   let q2750 := Cash.Proof.node q2730 q2747
   let q2751 := Cash.Proof.node q2710 q2750
   have q2752 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2710 q2750) (@Cash.Proof.aj ℝ q6 q2709 q2751)
   let q2753 := Cash.Proof.node q2746 q2729
   let q2754 := Cash.Proof.node q2709 q2751
   have q2755 := Cash.Proof.right1 _ _ _ _ _ q2752 (@Cash.Proof.aj ℝ q6 q2753 q2754)
   have q2756 := @Cash.Proof.aj ℝ q6 q2712 (Cash.Proof.node q2753 q2754)
   have q2757 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ q2714 q2749 (Cash.Proof.left1 _ _ _ _ _ q2755 q2756)
   have q2758 := @Cash.Proof.aLeaf ℝ q6 q658 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2759 := @Cash.Proof.cLeaf ℝ q6 q658 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2760 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1152)
   have q2761 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q652) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q733) q840 q2758 (Cash.Proof.left0 _ _ _ _ _ q2759 q2760)
   have q2762 := @Cash.Proof.cLeaf ℝ q6 q1152 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2763 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q658) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1152) (Cash.Proof.leaf ⟨2, 0, 0⟩ q658) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1152) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2759 q2762
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2764 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q658) rfl
   have q2765 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1152) rfl
   let q2766 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1152
   have q2767 := Cash.Proof.mulL _ _ _ _ _ _ q2764 q2765 (@Cash.Proof.aj ℝ q6 q659 q2766)
   have q2768 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2767 (Cash.L.negD _ _ 4 q2763 (Cash.L.packD _ _ q2761))
   have q2769 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q659 q2766) Cash.Proof.Kind.eq q2768
   have q2770 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 40960000, 0⟩) (⟨0, 40960000, 0⟩) (@Cash.Proof.epsR ℝ q6 q658) rfl
   have q2771 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 40960000, 0⟩) (⟨20480000, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1152) rfl
   let q2772 := Cash.Proof.leaf ⟨0, 40960000, 0⟩ q658
   let q2773 := Cash.Proof.leaf ⟨20480000, 0, 0⟩ q1152
   have q2774 := Cash.Proof.mulL _ _ _ _ _ _ q2770 q2771 (@Cash.Proof.aj ℝ q6 q2772 q2773)
   have q2775 := @Cash.Proof.aLeaf ℝ q6 q245 (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2776 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q2777 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q1040)
   have q2778 := Cash.L.sqLinked _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q244) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q1036) q1323 q2775 (Cash.Proof.left0 _ _ _ _ _ q2776 q2777)
   have q2779 := @Cash.Proof.cLeaf ℝ q6 q1040 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2780 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨0, 2, 0⟩ q245) (Cash.Proof.leaf ⟨1, 0, 0⟩ q1040) (Cash.Proof.leaf ⟨2, 0, 0⟩ q245) (Cash.Proof.leaf ⟨0, 1, 0⟩ q1040) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2776 q2779
     (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2781 := Cash.Proof.mLeaf _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 1⟩) (⟨1, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
   have q2782 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 1⟩) (⟨0, 1, 1⟩) (@Cash.Proof.epsR ℝ q6 q1040) rfl
   let q2783 := Cash.Proof.leaf ⟨0, 1, 1⟩ q1040
   have q2784 := Cash.Proof.mulL _ _ _ _ _ _ q2781 q2782 (@Cash.Proof.aj ℝ q6 q246 q2783)
   have q2785 := Cash.L.posScaleD _ _ _ 4 (@Cash.Proof.hpos ℝ q6 (⟨1, 0, 1⟩) rfl) q2784 (Cash.L.negD _ _ 4 q2780 (Cash.L.packD _ _ q2778))
   have q2786 := @Cash.L.unpackD ℝ q6 (Cash.Proof.node q246 q2783) Cash.Proof.Kind.eq q2785
   have q2787 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 12800019199872, 0⟩) (⟨0, 12800019199872, 0⟩) (@Cash.Proof.epsR ℝ q6 q245) rfl
   have q2788 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 1⟩) (⟨0, 12800019199872, 0⟩) (⟨6400009599936, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q1040) rfl
   let q2789 := Cash.Proof.leaf ⟨0, 12800019199872, 0⟩ q245
   let q2790 := Cash.Proof.leaf ⟨6400009599936, 0, 0⟩ q1040
   have q2791 := Cash.Proof.mulL _ _ _ _ _ _ q2787 q2788 (@Cash.Proof.aj ℝ q6 q2789 q2790)
   let q2793 := Cash.Proof.node q257 (Cash.Proof.node q2168 (Cash.Proof.leaf ⟨0, 1, 0⟩ q944))
   have q2794 := @Cash.Proof.cLeaf ℝ q6 q2167 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2795 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨1, 0, 0⟩ q944)
   have q2796 := Cash.Proof.both _ _ _ _ _ _ _ q258 (Cash.Proof.left0 _ _ _ _ _ q2794 q2795) q2795
   have q2797 := Cash.L.prodLinked _ _ _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q270) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q248) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q268) q368
     (@Cash.Proof.ajs ℝ q6 q2168 q257) q2796
   have q2798 := @Cash.L.weaken ℝ _ q268 1 3 rfl (Cash.L.refute _ _ q370)
   have q2799 := @Cash.Proof.cLeaf ℝ q6 q2167 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q2800 := @Cash.Proof.cLeaf ℝ q6 q944 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q2801 := @Cash.Proof.both ℝ _ q2168 (Cash.Proof.leaf ⟨0, 1, 0⟩ q944) (Cash.Proof.leaf ⟨0, 1, 0⟩ q2167) (Cash.Proof.leaf ⟨1, 0, 0⟩ q944) Cash.Proof.z Cash.Proof.z Cash.Proof.z q2799 q2800 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2802 := Cash.Proof.both _ _ _ _ _ _ _ q1332 q2801 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2804 := fun (q2792 : Cash.L.D q2793 3) => Cash.L.orClash _ _ _ _ q2797 q2798 (Cash.L.negD _ _ _ q2802 q2792)
   have q2805 := @Cash.L.unpackD ℝ q6 q2793 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2804)
   have q2806 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200076799488, 0⟩) (⟨0, 51200076799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q249) rfl
   have q2807 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 51200076799488, 0⟩) (⟨0, 51200076799488, 0⟩) (@Cash.Proof.epsR ℝ q6 q2167) rfl
   have q2808 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 51200076799488, 0⟩) (⟨51200076799488, 0, 0⟩) (@Cash.Proof.epsR ℝ q6 q944) rfl
   let q2809 := Cash.Proof.leaf ⟨0, 51200076799488, 0⟩ q2167
   let q2810 := Cash.Proof.leaf ⟨51200076799488, 0, 0⟩ q944
   have q2811 := Cash.Proof.mulL _ _ _ _ _ _ q2807 q2808 (@Cash.Proof.aj ℝ q6 q2809 q2810)
   let q2812 := Cash.Proof.leaf ⟨0, 51200076799488, 0⟩ q249
   have q2813 := @Cash.Proof.aj ℝ q6 q2812 (Cash.Proof.node q2809 q2810)
   have q2814 := Cash.Proof.heqMul _ _ _ q2805 (Cash.Proof.mulL _ _ _ _ _ _ q2806 q2811 q2813)
   have q2815 := Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2786 q2791) q2814 (@Cash.Proof.both ℝ _ q2789 q2790 q2812 _ _ _ _ (@Cash.Proof.aj ℝ _ q2789 q2812) (@Cash.Proof.right1 ℝ _ q2809 q2810 q2790 _ _
     (@Cash.Proof.aj ℝ _ q2790 q2810) (@Cash.Proof.aj ℝ _ q2809 _)) (@Cash.Proof.aj ℝ _ _ _))
   have q2816 := Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _ (Cash.Proof.heqMul _ _ _ q2769 q2774) q2815 (@Cash.Proof.both ℝ _ q2772 q2773 _ _ _ _ _ (@Cash.Proof.right0 ℝ _ q2789 q2812 q2772 _ _ (@Cash.Proof.ajs ℝ _ q2772 q2789)
     (@Cash.Proof.aj ℝ _ _ q2812)) (@Cash.Proof.right1 ℝ _ q2809 _ q2773 _ _ (@Cash.Proof.aj ℝ _ q2773 _) (@Cash.Proof.aj ℝ _ q2809 _)) (@Cash.Proof.aj ℝ _ _ _))
   let q2817 := Cash.Proof.node q2789 q2772
   let q2818 := Cash.Proof.node q2812 q2712
   have q2819 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2712 q2812) (@Cash.Proof.aj ℝ q6 q2817 q2818)
   let q2820 := Cash.Proof.node q2809 q2729
   have q2821 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2729 q2809) (@Cash.Proof.aj ℝ q6 q2746 q2820)
   let q2822 := Cash.Proof.node q2773 (Cash.Proof.node q2790 q2810)
   let q2823 := Cash.Proof.node q2751 q2822
   have q2824 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2751 q2822) (@Cash.Proof.aj ℝ q6 q2709 q2823)
   let q2825 := Cash.Proof.node q2746 q2820
   let q2826 := Cash.Proof.node q2709 q2823
   have q2827 := Cash.Proof.both _ _ _ _ _ _ _ q2821 q2824 (@Cash.Proof.aj ℝ q6 q2825 q2826)
   have q2828 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2817 q2818) (Cash.Proof.node q2825 q2826)
   have q2829 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2757 q2816 (Cash.Proof.both _ _ _ _ _ _ _ q2819 q2827 q2828)
   have q2830 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨0, 6553609830334464, 0⟩) (⟨0, 51200076799488, 0⟩) (⟨0, 6604809907133952, 0⟩) rfl
   let q2831 := Cash.Proof.leaf ⟨0, 6604809907133952, 0⟩ q249
   have q2832 := Cash.Proof.right0 _ _ _ _ _ q2830 (@Cash.Proof.aj ℝ q6 q2831 q2712)
   let q2833 := Cash.Proof.node q2831 q2712
   have q2834 := Cash.Proof.left0 _ _ _ _ _ q2832 (@Cash.Proof.aj ℝ q6 q2833 q2657)
   let q2835 := Cash.Proof.node q2833 q2657
   have q2836 := Cash.Proof.right1 _ _ _ _ _ q2834 (@Cash.Proof.aj ℝ q6 q2817 q2835)
   let q2837 := Cash.Proof.node q2689 q2746
   have q2838 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2689 q2746) (@Cash.Proof.aj ℝ q6 q2837 q2820)
   let q2839 := Cash.Proof.node q2658 (Cash.Proof.leaf ⟨3276804915167232, 0, 0⟩ q1166)
   let q2840 := Cash.Proof.node q2839 q2690
   let q2841 := Cash.Proof.node q2840 q2823
   have q2842 := Cash.Proof.right1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2840 q2823) (@Cash.Proof.aj ℝ q6 q2709 q2841)
   let q2843 := Cash.Proof.node q2837 q2820
   let q2844 := Cash.Proof.node q2709 q2841
   have q2845 := Cash.Proof.both _ _ _ _ _ _ _ q2838 q2842 (@Cash.Proof.aj ℝ q6 q2843 q2844)
   have q2846 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2817 q2835) (Cash.Proof.node q2843 q2844)
   have q2847 := Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2692 q2829 (Cash.Proof.both _ _ _ _ _ _ _ q2836 q2845 q2846)
   have q2848 := @Cash.Proof.aLeaf ℝ q6 q249 (⟨0, 102400153598976, 0⟩) (⟨0, 6604809907133952, 0⟩) (⟨0, 6707210060732928, 0⟩) rfl
   let q2849 := Cash.Proof.leaf ⟨0, 6707210060732928, 0⟩ q249
   have q2850 := Cash.Proof.left0 _ _ _ _ _ q2848 (@Cash.Proof.aj ℝ q6 q2849 q2424)
   let q2851 := Cash.Proof.node q2849 q2424
   have q2852 := Cash.Proof.right0 _ _ _ _ _ q2850 (@Cash.Proof.aj ℝ q6 q2851 q2712)
   let q2853 := Cash.Proof.node q2442 q2657
   have q2854 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2442 q2657) (@Cash.Proof.aj ℝ q6 q2853 q2604)
   let q2855 := Cash.Proof.node q2851 q2712
   let q2856 := Cash.Proof.node q2853 q2604
   have q2857 := Cash.Proof.both _ _ _ _ _ _ _ q2852 q2854 (@Cash.Proof.aj ℝ q6 q2855 q2856)
   have q2858 := @Cash.Proof.aj ℝ q6 (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2789
   let q2859 := Cash.Proof.node (Cash.Proof.leaf ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2789
   have q2860 := Cash.Proof.left0 _ _ _ _ _ q2858 (@Cash.Proof.aj ℝ q6 q2859 q2527)
   let q2861 := Cash.Proof.node q2624 q2772
   have q2862 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2624 q2772) (@Cash.Proof.aj ℝ q6 q2861 q2545)
   let q2863 := Cash.Proof.node q2859 q2527
   let q2864 := Cash.Proof.node q2861 q2545
   have q2865 := Cash.Proof.both _ _ _ _ _ _ _ q2860 q2862 (@Cash.Proof.aj ℝ q6 q2863 q2864)
   have q2866 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2863 q2864) (Cash.Proof.node q2855 q2856)
   have q2867 := @Cash.Proof.cLeaf ℝ q6 q2498 (⟨160000, 0, 0⟩) (⟨0, 160000, 0⟩) rfl
   have q2868 := @Cash.Proof.left1 ℝ _ q2492 (Cash.Proof.leaf ⟨160000, 0, 0⟩ q2498) q2709 Cash.Proof.z q2492 q2867 (@Cash.Proof.azr ℝ q6 q2492)
   have q2869 := Cash.Proof.left0 _ _ _ _ _ q2868 (@Cash.Proof.aj ℝ q6 q2492 q2567)
   let q2870 := Cash.Proof.node q2492 q2567
   have q2871 := Cash.Proof.left0 _ _ _ _ _ q2869 (@Cash.Proof.aj ℝ q6 q2870 q2607)
   let q2872 := Cash.Proof.node q2870 q2607
   have q2873 := Cash.Proof.left1 _ _ _ _ _ q2871 (@Cash.Proof.aj ℝ q6 q2481 q2872)
   let q2874 := Cash.Proof.node q2481 q2872
   have q2875 := Cash.Proof.left1 _ _ _ _ _ q2873 (@Cash.Proof.aj ℝ q6 q2470 q2874)
   have q2876 := @Cash.Proof.cLeaf ℝ q6 q2485 (⟨0, 1600000000, 0⟩) (⟨1600000000, 0, 0⟩) rfl
   have q2877 := @Cash.Proof.cLeaf ℝ q6 q2474 (⟨0, 8, 0⟩) (⟨8, 0, 0⟩) rfl
   have q2878 := @Cash.Proof.both ℝ _ q2493 q2482 q2730 q2747 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2876 q2877 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2879 := @Cash.Proof.right1 ℝ _ q2710 q2750 q2617 Cash.Proof.z q2710 q2878 (@Cash.Proof.azr ℝ q6 q2710)
   let q2880 := Cash.Proof.node q2710 q2822
   have q2881 := @Cash.Proof.right0 ℝ _ q2751 q2822 q2617 q2710 q2880 q2879 (@Cash.Proof.aj ℝ q6 q2710 q2822)
   have q2882 := @Cash.Proof.right1 ℝ _ q2840 q2823 q2617 q2880 (Cash.Proof.node q2840 q2880) q2881 (@Cash.Proof.aj ℝ q6 q2840 q2880)
   have q2883 := Cash.Proof.both _ _ _ _ _ _ _ q2875 q2882 (@Cash.Proof.aj ℝ _ _ _)
   let q2884 := Cash.Proof.node q2570 q2689
   have q2885 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2570 q2689) (@Cash.Proof.aj ℝ q6 q2884 q2746)
   let q2886 := Cash.Proof.node q2425 q2809
   let q2887 := Cash.Proof.node q2729 q2606
   have q2888 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2425 q2809) (@Cash.Proof.ajs ℝ q6 q2606 q2729) (@Cash.Proof.aj ℝ q6 q2886 q2887)
   let q2889 := Cash.Proof.node q2884 q2746
   let q2890 := Cash.Proof.node q2886 q2887
   have q2891 := Cash.Proof.both _ _ _ _ _ _ _ q2885 q2888 (@Cash.Proof.aj ℝ q6 q2889 q2890)
   have q2892 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2889 q2890) (Cash.Proof.node (Cash.Proof.node q2470 q2874) (Cash.Proof.node q2840 q2880))
   have q2893 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2865 q2857 q2866) (Cash.Proof.both _ _ _ _ _ _ _ q2891 q2883 q2892) (@Cash.Proof.aj ℝ _ _ _)
   have q2894 := Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q2642 q2847 q2893
   let q2895 := Cash.Proof.node q2065 q2772
   have q2896 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2065 q2772) (@Cash.Proof.aj ℝ q6 q2895 q2028)
   let q2897 := Cash.Proof.node q2895 q2028
   have q2898 := Cash.Proof.left0 _ _ _ _ _ q2896 (@Cash.Proof.aj ℝ q6 q2897 q2015)
   let q2899 := Cash.Proof.node q2123 q2624
   let q2900 := Cash.Proof.node q2897 q2015
   have q2901 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2123 q2624) q2898 (@Cash.Proof.aj ℝ q6 q2899 q2900)
   let q2902 := Cash.Proof.node q2899 q2900
   have q2903 := Cash.Proof.right0 _ _ _ _ _ q2901 (@Cash.Proof.aj ℝ q6 q2902 q2545)
   let q2904 := Cash.Proof.node q2863 q2285
   have q2905 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ q6 q2285 q2863) (@Cash.Proof.aj ℝ q6 q2904 q2237)
   have q2906 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2904 q2237) (Cash.Proof.node q2902 q2545)
   let q2907 := Cash.Proof.node q2369 q2657
   have q2908 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2369 q2657) (@Cash.Proof.aj ℝ q6 q2106 q2907)
   let q2909 := Cash.Proof.node q2106 q2907
   have q2910 := Cash.Proof.right1 _ _ _ _ _ q2908 (@Cash.Proof.aj ℝ q6 q2442 q2909)
   let q2911 := Cash.Proof.node q2442 q2909
   let q2912 := Cash.Proof.node q2372 q2604
   have q2913 := Cash.Proof.both _ _ _ _ _ _ _ q2910 (@Cash.Proof.aj ℝ q6 q2372 q2604) (@Cash.Proof.aj ℝ q6 q2911 q2912)
   have q2914 := @Cash.Proof.aLeaf ℝ q6 q655 (⟨0, 7680000, 0⟩) (⟨0, 160000, 0⟩) (⟨0, 7840000, 0⟩) rfl
   let q2915 := Cash.Proof.node q2083 q2851
   let q2916 := Cash.Proof.leaf ⟨0, 7840000, 0⟩ q655
   have q2917 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2083 q2851) q2914 (@Cash.Proof.aj ℝ q6 q2915 q2916)
   have q2918 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2915 q2916) (Cash.Proof.node q2911 q2912)
   have q2919 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2905 q2903 q2906) (Cash.Proof.both _ _ _ _ _ _ _ q2917 q2913 q2918) (@Cash.Proof.aj ℝ _ _ _)
   have q2920 := @Cash.Proof.cLeaf ℝ q6 q1958 (⟨320000, 0, 0⟩) (⟨0, 320000, 0⟩) rfl
   have q2921 := @Cash.Proof.cLeaf ℝ q6 q1973 (⟨800000000, 0, 0⟩) (⟨0, 800000000, 0⟩) rfl
   have q2922 := @Cash.Proof.left0 ℝ _ q1993 q2134 q2689 Cash.Proof.z q2134 q2921 (@Cash.Proof.azl ℝ q6 q2134)
   have q2923 := @Cash.Proof.both ℝ _ q2136 q2381 q2570 q2689 Cash.Proof.z q2134 q2134 q2920 q2922 (@Cash.Proof.azl ℝ q6 q2134)
   have q2924 := @Cash.Proof.cLeaf ℝ q6 q2087 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q2925 := @Cash.Proof.left1 ℝ _ q2084 q2107 q2746 Cash.Proof.z q2084 q2924 (@Cash.Proof.azr ℝ q6 q2084)
   have q2926 := @Cash.Proof.left1 ℝ _ q2113 q2114 q2746 q2084 (Cash.Proof.node q2113 q2084) q2925 (@Cash.Proof.aj ℝ q6 q2113 q2084)
   have q2927 := @Cash.Proof.aj ℝ q6 q2134 (Cash.Proof.node q2113 q2084)
   have q2928 := @Cash.Proof.cLeaf ℝ q6 q2310 (⟨5120000, 0, 0⟩) (⟨0, 5120000, 0⟩) rfl
   have q2929 := @Cash.Proof.left1 ℝ _ q2305 q2330 q2606 Cash.Proof.z q2305 q2928 (@Cash.Proof.azr ℝ q6 q2305)
   have q2930 := @Cash.Proof.cLeaf ℝ q6 q2256 (⟨3200000000, 0, 0⟩) (⟨0, 3200000000, 0⟩) rfl
   have q2931 := @Cash.Proof.left1 ℝ _ q2251 q2277 q2729 Cash.Proof.z q2251 q2930 (@Cash.Proof.azr ℝ q6 q2251)
   let q2932 := Cash.Proof.node q2289 q2251
   have q2933 := @Cash.Proof.left1 ℝ _ q2289 q2290 q2729 q2251 q2932 q2931 (@Cash.Proof.aj ℝ q6 q2289 q2251)
   have q2934 := Cash.Proof.both _ _ _ _ _ _ _ q2933 q2929 (@Cash.Proof.aj ℝ q6 q2932 q2305)
   have q2935 := @Cash.Proof.cLeaf ℝ q6 q2167 (⟨51200076799488, 0, 0⟩) (⟨0, 51200076799488, 0⟩) rfl
   let q2936 := Cash.Proof.node q2151 q2425
   have q2937 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.aj ℝ q6 q2151 q2425) q2935 (@Cash.Proof.azr ℝ q6 q2936)
   have q2938 := @Cash.Proof.aj ℝ q6 q2936 (Cash.Proof.node q2932 q2305)
   have q2939 := Cash.Proof.both _ _ _ _ _ _ _ (Cash.Proof.both _ _ _ _ _ _ _ q2923 q2926 q2927) (Cash.Proof.both _ _ _ _ _ _ _ q2937 q2934 q2938) (@Cash.Proof.aj ℝ _ _ _)
   have q2940 := @Cash.Proof.cLeaf ℝ q6 q2164 (⟨0, 102400153598976, 0⟩) (⟨102400153598976, 0, 0⟩) rfl
   have q2941 := @Cash.Proof.cLeaf ℝ q6 q2298 (⟨0, 409600614395904, 0⟩) (⟨409600614395904, 0, 0⟩) rfl
   have q2942 := @Cash.Proof.azl ℝ q6 (Cash.Proof.leaf ⟨246703931623295320014295800000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q2943 := @Cash.Proof.aj ℝ q6 q2161 (Cash.Proof.leaf ⟨246703931623295320014295800000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q2944 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.right0 _ _ _ _ _ q2941 q2942) q2943
   let q2945 := Cash.Proof.node q2161 (Cash.Proof.leaf ⟨246703931623295320014295800000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps))
   have q2946 := Cash.Proof.both _ _ _ _ _ _ _ q2940 q2944 (@Cash.Proof.azl ℝ q6 q2945)
   have q2947 := @Cash.Proof.cLeaf ℝ q6 q1974 (⟨0, 800000000, 0⟩) (⟨800000000, 0, 0⟩) rfl
   have q2948 := @Cash.Proof.cLeaf ℝ q6 q2244 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
   have q2949 := @Cash.Proof.right0 ℝ _ q2528 q2562 q2252 Cash.Proof.z q2562 q2948 (@Cash.Proof.azl ℝ q6 q2562)
   have q2950 := @Cash.Proof.both ℝ _ q1994 q2252 q2492 q2567 Cash.Proof.z q2562 q2562 q2947 q2949 (@Cash.Proof.azl ℝ q6 q2562)
   have q2951 := @Cash.Proof.cLeaf ℝ q6 q2193 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
   have q2952 := @Cash.Proof.cLeaf ℝ q6 q2257 (⟨0, 3200000000, 0⟩) (⟨3200000000, 0, 0⟩) rfl
   have q2953 := Cash.Proof.both _ _ _ _ _ _ _ q2951 q2952 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2954 := Cash.Proof.both _ _ _ _ _ _ _ q2950 q2953 (@Cash.Proof.azr ℝ q6 q2562)
   have q2955 := @Cash.Proof.right1 ℝ _ q2481 q2872 q2389 q2562 (Cash.Proof.node q2481 q2562) q2954 (@Cash.Proof.aj ℝ q6 q2481 q2562)
   have q2956 := Cash.Proof.both _ _ _ _ _ _ _ q2946 q2955 (@Cash.Proof.aj ℝ _ q2945 _)
   have q2957 := @Cash.Proof.cLeaf ℝ q6 q2144 (⟨0, 400000000, 0⟩) (⟨400000000, 0, 0⟩) rfl
   have q2958 := @Cash.Proof.right1 ℝ _ q2839 q2690 q2152 Cash.Proof.z q2839 q2957 (@Cash.Proof.azr ℝ q6 q2839)
   have q2959 := @Cash.Proof.right0 ℝ _ q2840 q2880 q2152 q2839 (Cash.Proof.node q2839 q2880) q2958 (@Cash.Proof.aj ℝ q6 q2839 q2880)
   have q2960 := @Cash.Proof.aj ℝ q6 (Cash.Proof.node q2945 (Cash.Proof.node q2481 q2562)) (Cash.Proof.node q2839 q2880)
   have q2961 := Cash.Proof.both _ _ _ _ _ _ _ q2939 (Cash.Proof.both _ _ _ _ _ _ _ q2956 q2959 q2960) (@Cash.Proof.aj ℝ _ _ _)
   have q2962 := Cash.Proof.both _ _ _ _ _ _ _ q2919 q2961 (@Cash.Proof.aj ℝ _ _ _)
   have q2964 := @Cash.Proof.cLeaf ℝ q6 q402 (⟨40000, 0, 0⟩) (⟨0, 40000, 0⟩) rfl
   have q2965 := @Cash.Proof.cLeaf ℝ q6 Cash.Proof.eps (⟨42750533624899993343776673363961, 0, 4464249⟩) (⟨0, 42750533624899993343776673363961, 4464249⟩) rfl
   have q2966 := @Cash.Proof.cLeaf ℝ q6 q245 (⟨12800019199872, 0, 0⟩) (⟨0, 12800019199872, 0⟩) rfl
   have q2967 := @Cash.Proof.both ℝ _ (Cash.Proof.leaf ⟨42750533624899993343776673363961, 0, 4464249⟩ Cash.Proof.eps) q388 (Cash.Proof.leaf
     ⟨0, 42750533624899993343776673363961, 4464249⟩ Cash.Proof.eps) q2789 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2965 q2966 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2968 := Cash.Proof.both _ _ _ _ _ _ _ q2967 q2964 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2969 := @Cash.Proof.cLeaf ℝ q6 q444 (⟨100000000, 0, 0⟩) (⟨0, 100000000, 0⟩) rfl
   have q2970 := @Cash.Proof.both ℝ _ q1114 q450 q2863 q2285 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2968 q2969 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2971 := @Cash.Proof.cLeaf ℝ q6 q488 (⟨25600000000, 0, 0⟩) (⟨0, 25600000000, 0⟩) rfl
   have q2972 := @Cash.Proof.both ℝ _ q1116 q494 q2904 q2237 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2970 q2971 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2973 := @Cash.Proof.cLeaf ℝ q6 q510 (⟨640000, 0, 0⟩) (⟨0, 640000, 0⟩) rfl
   have q2974 := @Cash.Proof.cLeaf ℝ q6 q530 (⟨102400153598976, 0, 0⟩) (⟨0, 102400153598976, 0⟩) rfl
   have q2975 := @Cash.Proof.cLeaf ℝ q6 q540 (⟨0, 120000, 0⟩) (⟨120000, 0, 0⟩) rfl
   have q2976 := @Cash.Proof.both ℝ _ q536 q1075 q2412 q2544 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2974 q2975 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2977 := @Cash.Proof.both ℝ _ q525 q1077 q2123 q2624 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2973 q2976 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2978 := @Cash.Proof.cLeaf ℝ q6 q584 (⟨12800000000, 0, 0⟩) (⟨0, 12800000000, 0⟩) rfl
   have q2979 := @Cash.Proof.cLeaf ℝ q6 q658 (⟨40960000, 0, 0⟩) (⟨0, 40960000, 0⟩) rfl
   have q2980 := @Cash.Proof.both ℝ _ q638 q664 q2065 q2772 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2978 q2979 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2981 := @Cash.Proof.cLeaf ℝ q6 q109 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q2982 := @Cash.Proof.both ℝ _ q1894 q1257 q2895 q2028 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2980 q2981 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2983 := @Cash.Proof.cLeaf ℝ q6 q716 (⟨10240000, 0, 0⟩) (⟨0, 10240000, 0⟩) rfl
   have q2984 := @Cash.Proof.both ℝ _ q1897 q858 q2897 q2015 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2982 q2983 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2985 := @Cash.Proof.both ℝ _ q1079 q1899 q2899 q2900 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2977 q2984 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2986 := @Cash.Proof.cLeaf ℝ q6 q1017 (⟨60000, 0, 0⟩) (⟨0, 60000, 0⟩) rfl
   have q2987 := @Cash.Proof.left1 ℝ _ q11 q1024 q2545 Cash.Proof.z q11 q2986 (@Cash.Proof.azr ℝ q6 q11)
   have q2988 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1079 q1899) (Cash.Proof.node q11 q1024) q2902 q2545 Cash.Proof.z q11 q11 q2985 q2987 (@Cash.Proof.azl ℝ q6 q11)
   have q2989 := Cash.Proof.both _ _ _ _ _ _ _ q2972 q2988 (@Cash.Proof.azl ℝ q6 q11)
   have q2990 := @Cash.Proof.cLeaf ℝ q6 q1164 (⟨3276804915167232, 0, 0⟩) (⟨0, 3276804915167232, 0⟩) rfl
   have q2991 := @Cash.Proof.cLeaf ℝ q6 q249 (⟨6707210060732928, 0, 0⟩) (⟨0, 6707210060732928, 0⟩) rfl
   have q2992 := @Cash.Proof.cLeaf ℝ q6 q1217 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q2993 := @Cash.Proof.both ℝ _ q1916 q1243 q2849 q2424 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2991 q2992 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2994 := @Cash.Proof.both ℝ _ q1179 q1918 q2083 q2851 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2990 q2993 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2995 := @Cash.Proof.cLeaf ℝ q6 q655 (⟨7840000, 0, 0⟩) (⟨0, 7840000, 0⟩) rfl
   have q2996 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1179 q1918) (Cash.Proof.leaf ⟨7840000, 0, 0⟩ q655) q2915 q2916 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2994 q2995 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q2997 := @Cash.Proof.cLeaf ℝ q6 q1407 (⟨819201228791808, 0, 0⟩) (⟨0, 819201228791808, 0⟩) rfl
   have q2998 := @Cash.Proof.cLeaf ℝ q6 q1419 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have q2999 := @Cash.Proof.cLeaf ℝ q6 q1219 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
   have q3000 := @Cash.Proof.cLeaf ℝ q6 q1454 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q3001 := @Cash.Proof.both ℝ _ q1244 q1556 q2029 q2160 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2999 q3000 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3002 := @Cash.Proof.cLeaf ℝ q6 q1562 (⟨512, 0, 0⟩) (⟨0, 512, 0⟩) rfl
   have q3003 := @Cash.Proof.both ℝ _ q1854 q1582 q2369 q2657 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3001 q3002 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3004 := @Cash.Proof.both ℝ _ q1588 q1856 q2106 q2907 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2998 q3003 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3005 := @Cash.Proof.both ℝ _ q1413 q1858 q2442 q2909 Cash.Proof.z Cash.Proof.z Cash.Proof.z q2997 q3004 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3006 := @Cash.Proof.aLeaf ℝ q6 q13 (⟨29599999999, 0, 0⟩) (⟨0, 29600000000, 0⟩) (⟨0, 1, 0⟩) rfl
   have q3007 := @Cash.Proof.cLeaf ℝ q6 q1755 (⟨1024, 0, 0⟩) (⟨0, 1024, 0⟩) rfl
   have q3008 := @Cash.Proof.cLeaf ℝ q6 q1775 (⟨6400000000, 0, 0⟩) (⟨0, 6400000000, 0⟩) rfl
   have q3009 := @Cash.Proof.both ℝ _ q1769 q1796 q2561 q2603 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3007 q3008 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3010 := @Cash.Proof.both ℝ _ q1928 q1805 q2372 q2604 q14 Cash.Proof.z q14 q3006 q3009 (@Cash.Proof.azr ℝ q6 q14)
   have q3011 := @Cash.Proof.both ℝ _ (Cash.Proof.node q1413 q1858) (Cash.Proof.node q1928 q1805) q2911 q2912 Cash.Proof.z q14 q14 q3005 q3010 (@Cash.Proof.azl ℝ q6 q14)
   have q3012 := Cash.Proof.both _ _ _ _ _ _ _ q2996 q3011 (@Cash.Proof.azl ℝ q6 q14)
   have q3013 := Cash.Proof.both _ _ _ _ _ _ _ q2989 q3012 (@Cash.Proof.aj ℝ q6 q11 q14)
   have q3014 := @Cash.Proof.cLeaf ℝ q6 q1564 (⟨0, 1792, 0⟩) (⟨1792, 0, 0⟩) rfl
   have q3015 := @Cash.Proof.cLeaf ℝ q6 q1348 (⟨0, 4096, 0⟩) (⟨4096, 0, 0⟩) rfl
   have q3016 := @Cash.Proof.cLeaf ℝ q6 q1776 (⟨0, 6400000000, 0⟩) (⟨6400000000, 0, 0⟩) rfl
   have q3017 := @Cash.Proof.both ℝ _ q1358 q1797 q2049 q2066 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3015 q3016 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3018 := @Cash.Proof.cLeaf ℝ q6 q1404 (⟨0, 1638402457583616, 0⟩) (⟨1638402457583616, 0, 0⟩) rfl
   have q3019 := @Cash.Proof.both ℝ _ q1875 q1414 q2113 q2084 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3017 q3018 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3020 := @Cash.Proof.both ℝ _ q1823 q1877 q2134 (Cash.Proof.node q2113 q2084) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3014 q3019 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3021 := @Cash.Proof.cLeaf ℝ q6 q441 (⟨0, 200000000, 0⟩) (⟨200000000, 0, 0⟩) rfl
   have q3022 := @Cash.Proof.cLeaf ℝ q6 q678 (⟨0, 20000, 0⟩) (⟨20000, 0, 0⟩) rfl
   have q3023 := @Cash.Proof.both ℝ _ q451 q693 q2151 q2425 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3021 q3022 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3024 := @Cash.Proof.cLeaf ℝ q6 q1458 (⟨0, 10000, 0⟩) (⟨10000, 0, 0⟩) rfl
   have q3025 := @Cash.Proof.cLeaf ℝ q6 q975 (⟨0, 25600000000, 0⟩) (⟨25600000000, 0, 0⟩) rfl
   have q3026 := @Cash.Proof.cLeaf ℝ q6 q816 (⟨0, 100000000, 0⟩) (⟨100000000, 0, 0⟩) rfl
   have q3027 := @Cash.Proof.cLeaf ℝ q6 q458 (⟨0, 2560000, 0⟩) (⟨2560000, 0, 0⟩) rfl
   have q3028 := @Cash.Proof.both ℝ _ q1380 q468 (Cash.Proof.leaf ⟨100000000, 0, 0⟩ q816) q2213 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3026 q3027 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3029 := Cash.Proof.both _ _ _ _ _ _ _ q3028 q3025 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3030 := Cash.Proof.both _ _ _ _ _ _ _ q3029 q3024 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3031 := @Cash.Proof.cLeaf ℝ q6 q527 (⟨0, 204800307197952, 0⟩) (⟨204800307197952, 0, 0⟩) rfl
   have q3032 := @Cash.Proof.both ℝ _ q1938 q537 q2932 q2305 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3030 q3031 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3033 := @Cash.Proof.both ℝ _ q1145 q1940 q2936 (Cash.Proof.node q2932 q2305) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3023 q3032 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3034 := Cash.Proof.both _ _ _ _ _ _ _ q3020 q3033 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3035 := @Cash.Proof.cLeaf ℝ q6 q933 (⟨0, 160000, 0⟩) (⟨160000, 0, 0⟩) rfl
   have q3036 := @Cash.Proof.cLeaf ℝ q6 q1152 (⟨0, 20480000, 0⟩) (⟨20480000, 0, 0⟩) rfl
   have q3037 := @Cash.Proof.cLeaf ℝ q6 q1040 (⟨0, 6400009599936, 0⟩) (⟨6400009599936, 0, 0⟩) rfl
   have q3038 := @Cash.Proof.cLeaf ℝ q6 q944 (⟨0, 51200076799488, 0⟩) (⟨51200076799488, 0, 0⟩) rfl
   have q3039 := @Cash.Proof.both ℝ _ q1050 q954 q2790 q2810 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3037 q3038 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3040 := @Cash.Proof.both ℝ _ q1160 q1068 q2773 (Cash.Proof.node q2790 q2810) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3036 q3039 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3041 := Cash.Proof.both _ _ _ _ _ _ _ q3035 q3040 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3042 := @Cash.Proof.cLeaf ℝ q6 q1619 (⟨0, 256, 0⟩) (⟨256, 0, 0⟩) rfl
   have q3043 := @Cash.Proof.cLeaf ℝ q6 q1166 (⟨0, 3276804915167232, 0⟩) (⟨3276804915167232, 0, 0⟩) rfl
   have q3044 := Cash.Proof.both _ _ _ _ _ _ _ q3042 q3043 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3045 := Cash.Proof.both _ _ _ _ _ _ _ q3044 q3041 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3046 := @Cash.Proof.cLeaf ℝ q6 q228 (⟨0, 4, 0⟩) (⟨4, 0, 0⟩) rfl
   have q3047 := @Cash.Proof.cLeaf ℝ q6 q1566 (⟨0, 512, 0⟩) (⟨512, 0, 0⟩) rfl
   have q3048 := @Cash.Proof.both ℝ _ q238 q1584 q2481 q2562 Cash.Proof.z Cash.Proof.z Cash.Proof.z q3046 q3047 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3049 := @Cash.Proof.cLeaf ℝ q6 q1221 (⟨10000, 0, 0⟩) (⟨0, 10000, 0⟩) rfl
   have q3050 := @Cash.Proof.cLeaf ℝ q6 (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps) (⟨0, 246703931623295320014295800000, 17856⟩) (⟨246703931623295320014295800000, 0, 17856⟩) rfl
   have q3051 := @Cash.Proof.both ℝ _ q1246 (Cash.Proof.leaf ⟨0, 246703931623295320014295800000, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) q2161 (Cash.Proof.leaf
     ⟨246703931623295320014295800000, 0, 17856⟩ (Cash.Proof.pre (Cash.L.Lg (Cash.Proof.leaf ⟨2, 0, 0⟩ Cash.Proof.eps)) 1 Cash.Proof.eps)) Cash.Proof.z Cash.Proof.z Cash.Proof.z q3049 q3050 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3052 := Cash.Proof.both _ _ _ _ _ _ _ q3051 q3048 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3053 := Cash.Proof.both _ _ _ _ _ _ _ q3052 q3045 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3054 := Cash.Proof.both _ _ _ _ _ _ _ q3034 q3053 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)
   have q3055 := Cash.Proof.both _ _ _ _ _ _ _ q3013 q3054 (@Cash.Proof.azr ℝ _ _)
   have q3058 := fun (q1 : ¬Stage.leak t.toStage ≤ q4 ^ 5) => have q104 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ (Cash.Proof.normSub _ _ _ _ _ q100 q102 q103) (@Cash.Proof.negLE ℝ _ _ _ q1) :); have q115 := (fun
     (q94 : Cash.L.D q95 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q95) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q64) q106 q111 _ _ 1 _ q94 (Cash.L.refute _ _ q81) (Cash.L.packD _ _ q104)
     (@Cash.L.topD ℝ q6 q113) (@Eq.refl Bool true) :); have q117 := (fun (q48 : Cash.L.D q49 6) => Cash.L.Product.conflict _ _ _ q53 _ _ _ q48 (Cash.L.refute _ _ q93) (Cash.L.refute _ _ q115) rfl :); have q119 := (fun
     (q46 : Cash.L.D q47 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 1 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q117) (Cash.L.refute _ _ q117) q46 rfl :);
     have q121 := (fun (q44 : Cash.L.D q45 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 2 2 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q119)
     (Cash.L.refute _ _ q119) q44 rfl :); have q123 := (fun (q42 : Cash.L.D q43 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 4 4 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
     (Cash.L.refute _ _ q121) (Cash.L.refute _ _ q121) q42 rfl :); have q125 := (fun (q40 : Cash.L.D q41 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 8 1
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q123) (Cash.L.refute _ _ q117) q40 rfl :); have q127 := (fun (q38 : Cash.L.D q39 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.preB ℝ _ q7 _ _ _ 9 9 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q125) (Cash.L.refute _ _ q125) q38 rfl :); have q129 := (fun (q36 : Cash.L.D q37 6) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 18 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q127) (Cash.L.refute _ _ q117) q36 rfl :); have q131 := (fun (q34 : Cash.L.D q35 6) =>
     Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 19 19 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q129) (Cash.L.refute _ _ q129) q34 rfl :); have q133 := (fun
     (q32 : Cash.L.D q33 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 38 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q131) (Cash.L.refute _ _ q117) q32 rfl :);
     have q135 := (fun (q30 : Cash.L.D q31 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 39 39 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q133)
     (Cash.L.refute _ _ q133) q30 rfl :); have q137 := (fun (q28 : Cash.L.D q29 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 78 78 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
     (Cash.L.refute _ _ q135) (Cash.L.refute _ _ q135) q28 rfl :); have q139 := (fun (q26 : Cash.L.D q27 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 156 156
     (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q137) (Cash.L.refute _ _ q137) q26 rfl :); have q141 := (fun (q24 : Cash.L.D q25 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _
     (@Cash.Proof.preB ℝ _ q7 _ _ _ 312 312 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q139) (Cash.L.refute _ _ q139) q24 rfl :); have q143 := (fun (q22 : Cash.L.D q23 6) => Cash.L.Product.conflict _ _ _
     (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 624 1 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q141) (Cash.L.refute _ _ q117) q22 rfl :); have q145 := (fun (q20 : Cash.L.D q21 6) =>
     Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 625 625 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q143) (Cash.L.refute _ _ q143) q20 rfl :); have q147 := (fun
     (q18 : Cash.L.D q19 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 1250 1250 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q145) (Cash.L.refute _ _ q145) q18 rfl :);
     have q149 := (fun (q16 : Cash.L.D q17 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 2500 2500 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _ (Cash.L.refute _ _ q147)
     (Cash.L.refute _ _ q147) q16 rfl :); have q151 := (fun (q15 : Cash.L.D q9 6) => Cash.L.Product.conflict _ _ _ (@Cash.Proof.mLeaf ℝ _ _ _ q8 _ _ _ (@Cash.Proof.preB ℝ _ q7 _ _ _ 5000 5000 (@Cash.Proof.epsL ℝ _ _)) rfl) _ _ _
     (Cash.L.refute _ _ q149) (Cash.L.refute _ _ q149) q15 rfl :); have q207 := (fun (q5 : Cash.L.D (Cash.Proof.node q11 q14) 1) => Cash.L.OrderBox.conflict _ _ _ _ _ _ (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q9)
     (@Cash.L.linkGiven ℝ _ _ q12 _ _ (@Cash.Proof.normAtom ℝ _ q12) (@Cash.Proof.normAtom ℝ _ _)) (@Cash.Proof.left1 ℝ _ q9 _ _ _ q9 (@Cash.Proof.cLeaf ℝ _ _ _ _ rfl) (@Cash.Proof.azr ℝ _ q9)) (@Cash.Proof.left1 ℝ _ q11 q14 _ _ q11
     (@Cash.Proof.cLeaf ℝ _ q13 _ _ rfl) (@Cash.Proof.azr ℝ _ q11)) _ _ 6 _ (Cash.L.refute _ _ q151) (@Cash.L.topD ℝ _ _) (Cash.L.negD _ _ 5 q205 (Cash.L.packD _ _ q201)) q5 rfl :); have q212 := (@Cash.L.unpackD ℝ q6 (Cash.Proof.node
     (Cash.Proof.leaf ⟨0, 1, 0⟩ q10) q211) Cash.Proof.Kind.ge (Cash.L.negD _ _ _ q210 (Cash.L.refute _ _ q207)) :); have q1253 := (fun (q1251 : Cash.L.D q113 6) => Cash.L.OrderBox.conflict _ _ _ _ _ _
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q95) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q64) q106 q111 _ _ 1 _ (@Cash.L.topD ℝ q6 q95) (Cash.L.refute _ _ q81) (Cash.L.packD _ _ q104) q1251 rfl :);
     have q1254 := (@Cash.L.unpackD ℝ q6 q113 Cash.Proof.Kind.gt (Cash.L.refute _ _ q1253) :); have q1260 := (Cash.Proof.hmul _ _ _ _ _ q1254 (@Cash.Proof.hpos ℝ q6 (⟨10000, 0, 0⟩) rfl) q1259 :);
     have q1278 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ q1260 (Cash.Proof.heqMul _ _ _ q1272 q1277) (@Cash.Proof.both ℝ _ q1257 q1258 q1275 q1276 _ _ _ (@Cash.Proof.aj ℝ _ q1257 q1275) (@Cash.Proof.aj ℝ _ q1258 q1276)
     (@Cash.Proof.aj ℝ _ _ _)) :); have q1290 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1250 q1278 (Cash.Proof.left0 _ _ _ _ _ q1287 q1289) :);
     have q1307 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.gt _ _ _ q1185 q1290 q1306 :); have q1403 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ q1307 q1384 q1402 :);
     have q1575 := (@Cash.L.weaken ℝ _ q37 1 3 rfl (Cash.L.refute _ _ q129) :); have q1576 := (fun (q1561 : Cash.L.D q1567 3) => Cash.L.orClash _ _ _ _ q1574 q1575 q1561 :); have q1577 := (@Cash.L.unpackD ℝ q6 q1567 Cash.Proof.Kind.eq
     (Cash.L.refute _ _ q1576) :); have q1586 := (Cash.Proof.heqMul _ _ _ q1577 (Cash.Proof.mulL _ _ _ _ _ _ q1578 q1581 q1585) :); have q1587 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ q1560 q1586
     (@Cash.Proof.both ℝ _ _ _ q1582 _ _ _ _ (@Cash.Proof.left1 ℝ _ q1449 q1556 q1582 _ _ (@Cash.Proof.aj ℝ _ q1556 q1582) (@Cash.Proof.aj ℝ _ q1449 _)) (@Cash.Proof.both ℝ _ q1557 q1450 q1583 q1584 _ _ _ (@Cash.Proof.ajs ℝ _ q1557 q1583)
     (@Cash.Proof.aj ℝ _ q1450 q1584) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1597 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ (Cash.Proof.heqMul _ _ _ q1429 q1432) q1587
     (Cash.Proof.right0 _ _ _ _ _ q1594 q1596) :); have q1626 := (@Cash.L.weaken ℝ _ q33 1 3 rfl (Cash.L.refute _ _ q133) :); have q1627 := (fun (q1617 : Cash.L.D q1620 3) => Cash.L.orClash _ _ _ _ q1625 q1626 q1617 :);
     have q1628 := (@Cash.L.unpackD ℝ q6 q1620 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1627) :); have q1636 := (Cash.Proof.heqMul _ _ _ q1628 (Cash.Proof.mulL _ _ _ _ _ _ q1629 q1632 q1635) :); have q1637 := (Cash.Proof.hadd _ _ _ _ _
     (Cash.Proof.heqMul _ _ _ q1611 q1616) q1636 (@Cash.Proof.right0 ℝ _ q1633 _ _ _ _ (@Cash.Proof.left1 ℝ _ q1614 q1615 q1633 _ _ (@Cash.Proof.aj ℝ _ q1615 q1633) (@Cash.Proof.aj ℝ _ q1614 _)) (@Cash.Proof.aj ℝ _ _ _)) :);
     have q1651 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.eq _ _ _ q1597 q1637 (Cash.Proof.both _ _ _ _ _ _ _ q1643 q1649 q1650) :); have q1661 := (Cash.Proof.hadd _ Cash.Proof.Kind.ge _ _ _ q1416 q1651
     (Cash.Proof.both _ _ _ _ _ _ _ q1655 q1659 q1660) :); have q1762 := (@Cash.L.weaken ℝ _ q41 1 3 rfl (Cash.L.refute _ _ q125) :); have q1763 := (fun (q1754 : Cash.L.D q1757 3) => Cash.L.orClash _ _ _ _ q1761 q1762 q1754 :);
     have q1764 := (@Cash.L.unpackD ℝ q6 q1757 Cash.Proof.Kind.eq (Cash.L.refute _ _ q1763) :); have q1773 := (Cash.Proof.heqMul _ _ _ q1764 (Cash.Proof.mulL _ _ _ _ _ _ q1765 q1768 q1772) :);
     have q1800 := (Cash.Proof.hadd _ _ _ _ _ q1773 q1799 (@Cash.Proof.both ℝ _ q1769 _ _ q1797 _ _ _ (@Cash.Proof.right1 ℝ _ _ q1796 q1769 _ _ (@Cash.Proof.aj ℝ _ q1769 q1796) (@Cash.Proof.aj ℝ _ _ _))
     (@Cash.Proof.left0 ℝ _ q1770 q1771 q1797 _ _ (@Cash.Proof.aj ℝ _ q1770 q1797) (@Cash.Proof.aj ℝ _ _ q1771)) (@Cash.Proof.aj ℝ _ _ _)) :); have q1816 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.eq _ _ _ q1753 q1800
     (Cash.Proof.both _ _ _ _ _ _ _ q1810 q1814 q1815) :); have q1838 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q1661 q1816 (Cash.Proof.both _ _ _ _ _ _ _ q1836 q1830 q1837) :);
     have q1891 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1403 q1838 q1890 :); have q1955 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1151 q1891 q1954 :);
     have q2021 := (@Cash.L.weaken ℝ _ q95 1 3 rfl (Cash.L.refute _ _ q115) :); have q2023 := (fun (q2019 : Cash.L.D q2020 3) => Cash.L.orClash _ _ _ _ (@Cash.L.prodLinked ℝ _ _ q49 q55 q95 q1569 q1227 q110 _ q2020
     (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q49) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q55) (@Cash.L.linkAtom ℝ q6 Cash.L.Rules.realLaw q95) q53 (@Cash.Proof.ajs ℝ _ q1569 q1227)
     (@Cash.Proof.both ℝ _ _ q1565 q1227 q1569 q110 _ q110 (@Cash.Proof.left1 ℝ _ q110 q1220 q1227 _ q110 q1234 (@Cash.Proof.azr ℝ q6 q110)) q1570 (@Cash.Proof.azr ℝ q6 q110))) q2021 q2019 :);
     have q2024 := (@Cash.L.unpackD ℝ q6 q2020 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2023) :); have q2032 := (Cash.Proof.heqMul _ _ _ q2024 (Cash.Proof.mulL _ _ _ _ _ _ q2030 q2025 q2031) :);
     have q2033 := (Cash.Proof.hadd Cash.Proof.Kind.eq _ _ _ _ q2018 q2032 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.both ℝ _ q2015 q1996 q2028 q2029 _ _ _ (@Cash.Proof.ajs ℝ _ q2015 q2028) (@Cash.Proof.ajs ℝ _ q1996 q2029)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ q1994 _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ q1994)) (@Cash.Proof.aj ℝ _ _ _)) :); have q2034 := (Cash.Proof.hadd _ Cash.Proof.Kind.eq _ _ _
     (Cash.Proof.heqMul _ _ _ q1968 q1971) q2033 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.right0 ℝ _ _ _ _ _ _ (@Cash.Proof.aj ℝ _ _ _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.right0 ℝ _ _ q1994 _ _ _ (@Cash.Proof.aj ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ q1994)) (@Cash.Proof.aj ℝ _ _ _)) :); have q2094 := (@Cash.L.weaken ℝ _ q23 1 3 rfl (Cash.L.refute _ _ q143) :); have q2100 := (fun (q2086 : Cash.L.D q2088 3) => Cash.L.orClash _ _ _ _ q2093 q2094
     (Cash.L.negD _ _ _ q2098 q2086) :); have q2101 := (@Cash.L.unpackD ℝ q6 q2088 Cash.Proof.Kind.eq (Cash.L.refute _ _ q2100) :); have q2109 := (Cash.Proof.heqMul _ _ _ q2101 (Cash.Proof.mulL _ _ _ _ _ _ q2102 q2105 q2108) :);
     have q2110 := (Cash.Proof.hadd _ _ _ _ _ (Cash.Proof.heqMul _ _ _ q2080 q2085) q2109 (@Cash.Proof.both ℝ _ q2083 q2084 q2106 _ _ _ _ (@Cash.Proof.aj ℝ _ q2083 q2106) (@Cash.Proof.right1 ℝ _ _ q2107 q2084 _ _
     (@Cash.Proof.aj ℝ _ q2084 q2107) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have q2120 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2068 q2110 q2119 :);
     have q2143 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.eq _ _ _ q2034 q2120 q2142 :); have q2394 := (Cash.Proof.hadd Cash.Proof.Kind.eq Cash.Proof.Kind.ge _ _ _ q2143 q2367 q2393 :);
     have q2963 := (Cash.Proof.hadd Cash.Proof.Kind.ge Cash.Proof.Kind.gt _ _ _ q2394 q2894 q2962 :); have q3056 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.gt _ _ _ q1955 q2963 q3055 :);
     have q3057 := (Cash.Proof.hadd _ Cash.Proof.Kind.gt _ _ _ q212 q3056 (@Cash.Proof.both ℝ _ _ q211 q11 q14 _ _ _ (@Cash.Proof.cLeaf ℝ _ q10 _ _ (@Eq.refl Bool true)) q543 (@Cash.Proof.azl ℝ q6 Cash.Proof.z)) :);
     (Cash.Proof.hfalse q3057 :)
   exact Classical.byContradiction q3058)

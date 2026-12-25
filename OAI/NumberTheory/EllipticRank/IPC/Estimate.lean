-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.IPC.Survey
public import OAI.NumberTheory.EllipticRank.IPC.Hybrid
public import OAI.NumberTheory.EllipticRank.IPC.Entropy

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.IPC
open Gems _root_.OAI.NumberTheory.EllipticRank.Inv LEX LEX.Env
open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test Read)
open scoped Classical
open Inv.Palette Inv.Palette.Wallet
open Trace

namespace Expedition
variable {E : Env} {P : Palette} {D : Expedition E P}

variable {K I : Shape P.g} {a b : Bundle P.W (K.prod I)}
    {k : Bundle P.W K} {i : Bundle P.W I}
    {A : D.Arm a} {J : Trio A b k i} {S V T : D.Stage}

abbrev Arm.one (A : D.Arm a) := A.stamp.one (K.prod I)

def Arm.compare (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) : Cold P :=
  (A.one.prod (k.prod i)).read 1 (fun u r => (u r).1 - (u r).2)

lemma Arm.compare_slots (A : D.Arm a) (k : Bundle P.W K) (i : Bundle P.W I) :
    (A.compare k i).slots = (SlotList.single (.key A.port)).prod (k.prod i).slots :=
  Bundle.slots_prod A.one (k.prod i)

namespace Trio.Runs

lemma compare (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    (A.cut.post T).τ.Good ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) ∧
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) =
      (A.cut.post T).τ.p ((A.cut.post T).foot + tap J.X 1 + tap J.F 1) := by
  let w : D.Draw A.one.slots := Draw.single A.head
  have wb : w.box = A.cut.give := Draw.single_box _
  have ws : w.beam A.one = A.out := Draw.solo_beam A.head
  let y := Draw.duo k i J.uk J.ui J.ki
  have yk : y.box ⊆ A.cut.keep T := by
    rw [Draw.duo_box]; exact Finset.union_subset h.k_keep h.i_keep

  have d : Disjoint w.box y.box := by rw [wb]; exact h.feasible.give_dis.symm.mono_right yk
  let x := Draw.duo A.one (k.prod i) w y d
  have xu : x.box ⊆ (A.cut.post T).box := by
    rw [Draw.duo_box,wb]
    exact Finset.union_subset (A.cut.mint T) (yk.trans (A.cut.save T))
  have xb : Disjoint x.box J.ub.box := by
    rw [Draw.duo_box,wb,Draw.duo_box]
    exact (h.feasible.give_dis.symm.mono_right h.b_keep).sup_left
      (J.bk.symm.sup_left J.bi.symm)
  have c := m.survey (A.one.prod (k.prod i)) b (fun u r => (u r).1 - (u r).2)
    (fun u r => (u r).2) x J.ub xu (h.b_keep.trans (A.cut.save T)) xb 1 1
  rw [Draw.duo_beam,Draw.duo_beam,ws] at c
  exact c

lemma quote (h : J.Runs T) (m : V.Model (A.cut.post T)) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      J.minorQ T + J.cableQ T + J.deltaQ T - wr b + we b + 26 * P.s.fee I.vol := by
  obtain ⟨g,e⟩ := h.compare m
  rw [e]
  have q := h.hybrid
  rw [Cut.tape,← h.feasible.foot, add_assoc, add_assoc] at q
  rw [add_assoc] at g ⊢
  rw [← Test.dil_one A.cut.freeze] at q
  apply le_trans (Cut.secant q g)
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   let qq3 := Arm.spark A T + Arm.dues D I + minorQ J T + cableQ J T + deltaQ J T - wr b + we b + 10 * Scale.dust P.s
   let qq4 := Cut.charge (Arm.cut A) T
   have qq5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 24)
   let qq6 := minorQ J T + cableQ J T + deltaQ J T - wr b + we b + 26 * Scale.fee P.s (Shape.vol I)
   let qq7 : (Cash.Proof.Setup ℝ) := { f := Real.instField, o := Real.linearOrder, h := Real.instIsStrictOrderedRing }
   have qq8 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normZero ℝ qq7) (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   let qq9 := Cash.Proof.pre (Shape.vol I) 1 Cash.Proof.eps
   have qq10 := @Cash.Proof.azr ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq9)
   have qq11 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Shape.vol I)) qq8 qq10
   have qq12 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq11 (@Shape.vol_nonneg P.g I)
   have qq13 := Grains.Proof.pos (⟨10, 0, 0⟩) _ Grains.Proof.eps_pos rfl
   have qq14 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsR ℝ qq7 qq9) rfl
   have qq15 := Grains.Proof.head _ _ _ _ (Grains.Proof.unpack _ _ (Scale.grain P.s))
   have qq16 := Grains.Proof.lower _ _ _ (Grains.Proof.b_one 1000000 rfl) qq15
   have qq17 := Grains.Proof.lower _ _ _ qq16 (@Grains.Proof.head _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s))))
   have qq18 := Grains.Proof.lower _ _ _ qq17 (@Grains.Proof.head _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq19 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq20 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 32 _ (@Grains.Proof.tail _ _ 1 _ (@Grains.Proof.tail _ _ 1 _ (Grains.Proof.unpack _ _ (Scale.grain P.s)))))
   have qq21 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq18 qq19) (Grains.Proof.head _ _ _ _ qq20)
   have qq22 := Grains.Proof.lower _ _ _ qq21 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq20))
   have qq23 := Grains.Proof.lower _ _ _ qq22 (@Grains.Proof.head _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq20)))
   have qq24 := Grains.Proof.head _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq20)))
   have qq25 := Grains.Proof.tail _ _ _ _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 1000000 _ (@Grains.Proof.tail _ _ 64 _ qq20)))
   have qq26 := Grains.Proof.lower _ _ _ (Grains.Proof.lower _ _ _ qq23 qq24) (Grains.Proof.head _ _ _ _ qq25)
   have qq27 := Grains.Proof.pre_pos _ 1 _ qq26 Grains.Proof.eps_pos
   have qq28 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Arm.spark A T)) (@Cash.Proof.normAtom ℝ qq7 (Arm.dues D I)) (@Cash.Proof.ajs ℝ _ _ _)
   let qq29 := Cash.Proof.pre (Arm.dues D I) 1 Cash.Proof.eps
   let qq30 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq29
   let qq31 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (minorQ J T) 1 Cash.Proof.eps)
   let qq32 := Cash.Proof.node qq31 qq30
   let qq33 := Cash.Proof.pre (Arm.spark A T) 1 Cash.Proof.eps
   let qq34 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq33
   have qq35 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq30 qq31) (@Cash.Proof.aj ℝ qq7 qq32 qq34)
   have qq36 := Cash.Proof.normAdd _ _ _ _ _ qq28 (@Cash.Proof.normAtom ℝ qq7 (minorQ J T)) qq35
   let qq37 := Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (cableQ J T) 1 Cash.Proof.eps)
   have qq38 := @Cash.Proof.aj ℝ qq7 qq32 (Cash.Proof.node qq37 qq34)
   have qq39 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq34 qq37) qq38
   have qq40 := Cash.Proof.normAdd _ _ _ _ _ qq36 (@Cash.Proof.normAtom ℝ qq7 (cableQ J T)) qq39
   have qq41 := Cash.Proof.normAdd _ _ _ _ _ qq40 (@Cash.Proof.normAtom ℝ qq7 (deltaQ J T)) (@Cash.Proof.left0 ℝ _ qq32 _ _ _ _ (@Cash.Proof.left1 ℝ _ qq31 qq30 _ _ _ (@Cash.Proof.aj ℝ _ qq30 _) (@Cash.Proof.aj ℝ _ qq31 _))
     (@Cash.Proof.aj ℝ _ _ _))
   have qq42 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (wr b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq43 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normAtom ℝ qq7 (wr b)) qq42
   have qq44 := Cash.Proof.normSub _ _ _ _ _ qq41 qq43 (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq37 qq34 _ _ _ (@Cash.Proof.aj ℝ _ qq34 _) (@Cash.Proof.aj ℝ _ qq37 _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq45 := @Cash.Proof.aj ℝ qq7 qq30 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (we b) 1 Cash.Proof.eps))
   let qq46 := Cash.Proof.node qq30 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (we b) 1 Cash.Proof.eps))
   let qq47 := Cash.Proof.pre (deltaQ J T) 1 Cash.Proof.eps
   have qq48 := @Cash.Proof.aj ℝ qq7 qq46 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq47)
   let qq49 := Cash.Proof.node qq46 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq47)
   have qq50 := Cash.Proof.left1 _ _ _ _ _ (Cash.Proof.left0 _ _ _ _ _ qq45 qq48) (@Cash.Proof.aj ℝ qq7 qq31 qq49)
   let qq51 := Cash.Proof.node qq31 qq49
   let qq52 := Cash.Proof.node qq37 (Cash.Proof.node qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (wr b) 1 Cash.Proof.eps)))
   have qq53 := Cash.Proof.left0 _ _ _ _ _ qq50 (@Cash.Proof.aj ℝ qq7 qq51 qq52)
   have qq54 := Cash.Proof.normAdd _ _ _ _ _ qq44 (@Cash.Proof.normAtom ℝ qq7 (we b)) qq53
   let qq55 := Scale.H P.s
   let qq56 := Cash.Proof.pre qq55⁻¹ 1 Cash.Proof.eps
   have qq57 := Cash.Proof.mLeaf _ _ _ (⟨10, 0, 0⟩) (⟨1, 0, 0⟩) (⟨10, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq56) rfl
   have qq58 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normNat ℝ qq7 10) (@Cash.Proof.normAtom ℝ qq7 (qq55⁻¹)) qq57
   let qq59 := Cash.Proof.leaf ⟨10, 0, 0⟩ qq56
   have qq60 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq59 qq51) qq52
   have qq61 := Cash.Proof.left0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq51 qq59) qq60
   let qq62 := Cash.Proof.pre qq4 1 Cash.Proof.eps
   have qq63 := @Cash.Proof.cLeaf ℝ qq7 qq62 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq64 := Cash.Proof.normNeg _ _ _ (@Cash.Proof.normMul ℝ _ _ qq4 _ _ _ (@Cash.Proof.normOne ℝ _) (@Cash.Proof.normAtom ℝ _ qq4) (@Cash.Proof.mLeaf ℝ _ _ _ _ _ _ _ (@Cash.Proof.epsL ℝ _ _) rfl)) qq63
   have qq65 := Cash.Proof.normSub qq3 _ _ _ _ (Cash.Proof.normAdd _ _ _ _ _ qq54 qq58 qq61) qq64 (@Cash.Proof.left0 ℝ _ _ qq52 _ _ _ (@Cash.Proof.left0 ℝ _ qq59 qq51 _ _ _ (@Cash.Proof.aj ℝ _ qq59 _) (@Cash.Proof.aj ℝ _ _ qq51))
     (@Cash.Proof.aj ℝ _ _ qq52))
   have qq66 := Cash.Proof.normSub _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ _ _ _ (@Cash.Proof.normAdd ℝ _ _ _ qq31 qq37 _ (@Cash.Proof.normAtom ℝ qq7 (minorQ J T)) (@Cash.Proof.normAtom ℝ qq7 (cableQ J T)) (@Cash.Proof.aj ℝ _ qq31 qq37))
     (@Cash.Proof.normAtom ℝ qq7 (deltaQ J T)) (@Cash.Proof.left0 ℝ _ qq31 qq37 _ _ _ (@Cash.Proof.aj ℝ _ qq31 _) (@Cash.Proof.aj ℝ _ _ qq37))) qq43 (@Cash.Proof.left1 ℝ _ _ qq37 _ _ _ (@Cash.Proof.aj ℝ _ qq37 _) (@Cash.Proof.aj ℝ _ _ _))
   have qq67 := Cash.Proof.normAdd _ _ _ _ _ qq66 (@Cash.Proof.normAtom ℝ qq7 (we b)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ qq31 _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.aj ℝ _ qq31 _)) (@Cash.Proof.aj ℝ _ _ _))
   let qq68 : ℝ := Nat.cast P.s.G
   let qq69 := qq68 ^ 64
   let qq70 := Cash.Proof.pre qq69⁻¹ 1 Cash.Proof.eps
   have qq71 := Cash.Proof.preL (Shape.vol I) _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq70)
   have qq72 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq71 (@Eq.refl Bool true)
   have qq73 := Cash.Proof.normMul _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (Shape.vol I)) (@Cash.Proof.normAtom ℝ qq7 (qq69⁻¹)) qq72
   have qq74 := Eq.trans (@Cash.Rules.div_rule ℝ qq7 (Shape.vol I) qq69) qq73
   have qq75 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 (qq55⁻¹)) qq74 (@Cash.Proof.aj ℝ _ _ _)
   have qq76 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq56) rfl
   let qq77 := Cash.Proof.pre (Shape.vol I) 1 qq70
   have qq78 := Cash.Proof.mLeaf _ _ _ (⟨26, 0, 0⟩) (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq77) (@Eq.refl Bool true)
   have qq79 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨26, 0, 0⟩ qq56) (Cash.Proof.leaf ⟨26, 0, 0⟩ qq77)
   let qq80 := Scale.dust P.s + Shape.vol I / qq69
   have qq81 := Cash.Proof.normMul _ qq80 _ _ _ (@Cash.Proof.normNat ℝ qq7 26) qq75 (Cash.Proof.mulR _ _ _ _ _ _ qq76 qq78 qq79)
   have qq82 := Cash.Proof.normAdd _ _ _ _ _ qq67 qq81 (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _) (@Cash.Proof.left0 ℝ _ qq37 _ _ _ _ (@Cash.Proof.aj ℝ _ qq37 _) (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.aj ℝ _ _ _))
   have qq83 := @Cash.Proof.cLeaf ℝ qq7 qq56 (⟨26, 0, 0⟩) (⟨0, 26, 0⟩) rfl
   have qq84 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (minorQ J T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq85 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (we b) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq86 := @Cash.Proof.cLeaf ℝ qq7 qq47 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq87 := Cash.Proof.both _ _ _ _ _ _ _ qq85 qq86 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq88 := Cash.Proof.both _ _ _ _ _ _ _ qq84 qq87 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq89 := Cash.Proof.both _ _ _ _ _ _ _ qq83 qq88 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq90 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (wr b) 1 Cash.Proof.eps) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq91 := @Cash.Proof.cLeaf ℝ qq7 (Cash.Proof.pre (cableQ J T) 1 Cash.Proof.eps) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq92 := @Cash.Proof.cLeaf ℝ qq7 qq77 (⟨26, 0, 0⟩) (⟨0, 26, 0⟩) rfl
   let qq93 := Cash.Proof.leaf ⟨0, 26, 0⟩ qq77
   have qq94 := @Cash.Proof.both ℝ _ qq37 (Cash.Proof.leaf ⟨26, 0, 0⟩ qq77) (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (cableQ J T) 1 Cash.Proof.eps)) qq93 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq91 qq92
     (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq95 := Cash.Proof.both _ _ _ _ _ _ _ qq94 qq90 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq96 := Cash.Proof.both _ _ _ _ _ _ _ qq89 qq95 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq97 := Cash.Proof.both _ _ _ _ _ _ _ qq84 (@Cash.Proof.both ℝ _ qq46 _ _ _ qq30 _ qq30 (@Cash.Proof.left1 ℝ _ qq30 _ _ _ qq30 qq85 (@Cash.Proof.azr ℝ _ qq30)) qq86 (@Cash.Proof.azr ℝ _ qq30)) (@Cash.Proof.azl ℝ qq7 qq30)
   have qq98 := @Cash.Proof.aLeaf ℝ qq7 qq56 (⟨10, 0, 0⟩) (⟨0, 26, 0⟩) (⟨0, 16, 0⟩) rfl
   let qq99 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq56
   let qq100 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq62
   have qq101 := Cash.Proof.left0 _ _ _ _ _ qq98 (@Cash.Proof.aj ℝ qq7 qq99 qq100)
   let qq102 := Cash.Proof.node qq99 qq100
   have qq103 := Cash.Proof.both _ _ _ _ _ _ _ qq101 qq97 (@Cash.Proof.aj ℝ qq7 qq102 qq30)
   have qq104 := @Cash.Proof.left1 ℝ _ qq34 (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (wr b) 1 Cash.Proof.eps)) (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre (wr b) 1 Cash.Proof.eps)) Cash.Proof.z qq34 qq90 (@Cash.Proof.azr ℝ qq7 qq34)
   have qq105 := @Cash.Proof.right0 ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ (Cash.Proof.pre (cableQ J T) 1 Cash.Proof.eps)) qq93 qq37 Cash.Proof.z qq93 qq91 (@Cash.Proof.azl ℝ qq7 qq93)
   have qq106 := Cash.Proof.both _ _ _ _ _ _ _ qq105 qq104 (@Cash.Proof.aj ℝ qq7 qq93 qq34)
   have qq107 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq102 qq30) (Cash.Proof.node qq93 qq34)
   have qq108 := Cash.Proof.normSub _ _ _ _ _ qq65 (Cash.Proof.normNeg qq6 _ _ qq82 qq96) (Cash.Proof.both _ _ _ _ _ _ _ qq103 qq106 qq107)
   have qq110 := Grains.Proof.pre_pos _ 64 _ (Grains.Proof.lower _ _ _ qq18 qq19) Grains.Proof.eps_pos
   have qq111 := Cash.Proof.preR qq68 _ _ _ 64 (@Cash.Proof.epsR ℝ qq7 qq56)
   have qq112 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) qq111 rfl
   have qq113 := Cash.Proof.preR qq68 _ _ _ 64 (@Cash.Proof.epsR ℝ qq7 qq62)
   have qq114 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq113 rfl
   let qq115 := Cash.Proof.pre qq68 64 qq56
   let qq116 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq115
   let qq117 := Cash.Proof.pre qq68 64 qq62
   let qq118 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq117
   have qq119 := Cash.Proof.mulL _ _ _ _ _ _ qq112 qq114 (@Cash.Proof.aj ℝ qq7 qq116 qq118)
   have qq120 := Cash.Proof.preR qq68 _ _ _ 64 (@Cash.Proof.epsR ℝ qq7 qq29)
   have qq121 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq120 rfl
   let qq122 := Cash.Proof.pre qq68 64 qq29
   have qq123 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq116 qq118) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq122)
   have qq124 := @Cash.Proof.preR ℝ _ qq68 qq77 Cash.Proof.eps qq77 64 (@Cash.Proof.epsR ℝ qq7 qq77)
   have qq125 := Cash.Proof.mLeaf _ _ _ (⟨0, 26, 0⟩) (⟨1, 0, 0⟩) (⟨0, 26, 0⟩) qq124 (@Eq.refl Bool true)
   have qq126 := Cash.Proof.preR qq68 _ _ _ 64 (@Cash.Proof.epsR ℝ qq7 qq33)
   have qq127 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq126 rfl
   let qq128 := Cash.Proof.pre qq68 64 qq77
   let qq129 := Cash.Proof.pre qq68 64 qq33
   have qq130 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.leaf ⟨0, 26, 0⟩ qq128) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq129)
   have qq131 := Cash.Proof.mulL _ _ _ _ _ _ (Cash.Proof.mulL _ _ _ _ _ _ qq119 qq121 qq123) (Cash.Proof.mulL _ _ _ _ _ _ qq125 qq127 qq130) (@Cash.Proof.aj ℝ _ _ _)
   have qq133 := Cash.Proof.preB qq68 _ _ _ 1 1 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq134 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq133 rfl
   have qq135 := Cash.Proof.powDouble _ _ _ _ (@Cash.Proof.normPowOne ℝ _ qq68 _ (@Cash.Proof.normAtom ℝ _ qq68)) qq134
   have qq136 := Cash.Proof.preB qq68 _ _ _ 2 2 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq137 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq136 rfl
   have qq138 := Cash.Proof.preB qq68 _ _ _ 4 4 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq139 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq138 rfl
   have qq140 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq135 qq137) qq139
   have qq141 := Cash.Proof.preB qq68 _ _ _ 8 8 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq142 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq141 rfl
   have qq143 := Cash.Proof.preB qq68 _ _ _ 16 16 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq144 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq143 rfl
   have qq145 := Cash.Proof.powDouble _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq140 qq142) qq144
   have qq146 := Cash.Proof.preB qq68 _ _ _ 32 32 (@Cash.Proof.epsL ℝ qq7 Cash.Proof.eps)
   have qq147 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq146 rfl
   have qq148 := Cash.Proof.preL qq68 _ _ _ 64 (@Cash.Proof.epsL ℝ qq7 qq70)
   have qq149 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq148 rfl
   have qq150 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq68 64 qq70)) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq151 := Grains.Proof.invert _ _ _ _ _ (Cash.Proof.powDouble _ _ _ _ qq145 qq147) (@Cash.Proof.normAtom ℝ qq7 (qq69⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq110 rfl) qq149 qq150
   have qq152 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨26, 0, 0⟩) (⟨0, 26, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq9) rfl
   have qq153 := @Cash.Proof.preR ℝ _ (Shape.vol I) qq70 Cash.Proof.eps qq70 1 (@Cash.Proof.epsR ℝ qq7 qq70)
   have qq154 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨26, 0, 0⟩) (⟨26, 0, 0⟩) (@Cash.Proof.preL ℝ _ qq68 qq70 qq9 qq77 64 qq153) (@Eq.refl Bool true)
   have qq155 := Cash.Proof.mulL _ _ _ _ _ _ qq152 qq154 (@Cash.Proof.aj ℝ _ _ _)
   have qq157 := Cash.Proof.preR qq55 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq56)
   have qq158 := Cash.Proof.mLeaf _ _ _ (⟨0, 16, 0⟩) (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq157) (@Eq.refl Bool true)
   have qq159 := Cash.Proof.preR qq55 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq62)
   have qq160 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq159) (@Eq.refl Bool true)
   let qq161 := Cash.Proof.pre qq55 1 qq56
   let qq162 := Cash.Proof.pre qq68 64 qq161
   let qq163 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq162
   let qq164 := Cash.Proof.pre qq68 64 (Cash.Proof.pre qq55 1 qq62)
   let qq165 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq164
   have qq166 := Cash.Proof.mulL _ _ _ _ _ _ qq158 qq160 (@Cash.Proof.aj ℝ qq7 qq163 qq165)
   have qq167 := Cash.Proof.preR qq55 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq9)
   have qq168 := Cash.Proof.mLeaf _ _ _ (⟨0, 26, 0⟩) (⟨1, 0, 0⟩) (⟨0, 26, 0⟩) qq167 rfl
   have qq169 := Cash.Proof.preR qq55 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq29)
   have qq170 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq169) (@Eq.refl Bool true)
   let qq171 := Cash.Proof.pre qq55 1 qq9
   let qq172 := Cash.Proof.leaf ⟨0, 26, 0⟩ qq171
   let qq173 := Cash.Proof.pre qq68 64 (Cash.Proof.pre qq55 1 qq29)
   let qq174 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq173
   have qq175 := Cash.Proof.mulL _ _ _ _ _ _ qq168 qq170 (@Cash.Proof.aj ℝ qq7 qq172 qq174)
   have qq176 := Cash.Proof.mulL _ _ _ _ _ _ qq166 qq175 (@Cash.Proof.aj ℝ _ _ _)
   have qq177 := Cash.Proof.preR qq55 _ _ _ 1 (@Cash.Proof.epsR ℝ qq7 qq33)
   have qq178 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq177) (@Eq.refl Bool true)
   let qq179 := Cash.Proof.node qq172 qq174
   let qq180 := Cash.Proof.pre qq68 64 (Cash.Proof.pre qq55 1 qq33)
   let qq181 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq180
   have qq182 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node (Cash.Proof.node qq163 qq165) qq179) qq181
   let qq184 := Cash.Proof.pre qq68 64 Cash.Proof.eps
   have qq185 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq184) rfl
   have qq186 := @Cash.Proof.preR ℝ _ qq68 qq161 Cash.Proof.eps qq161 64 (@Cash.Proof.epsR ℝ qq7 qq161)
   have qq187 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (⟨16, 0, 0⟩) qq186 (@Eq.refl Bool true)
   let qq188 := Cash.Proof.leaf ⟨0, 16, 0⟩ qq184
   let qq189 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq162
   have qq190 := Cash.Proof.mulL _ _ _ _ _ _ qq185 qq187 (@Cash.Proof.aj ℝ qq7 qq188 qq189)
   have qq191 := Cash.Proof.preL qq55 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq56)
   have qq192 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq191 rfl
   have qq193 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.leaf ⟨1, 0, 0⟩ qq161) (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps)
   have qq194 := Grains.Proof.invert _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq55) (@Cash.Proof.normAtom ℝ qq7 (qq55⁻¹)) (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq27 rfl) qq192 qq193
   have qq195 := @Cash.Proof.cLeaf ℝ qq7 qq162 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have qq196 := @Cash.Proof.left0 ℝ _ qq163 qq165 qq189 Cash.Proof.z qq165 qq195 (@Cash.Proof.azl ℝ qq7 qq165)
   have qq197 := @Cash.Proof.left0 ℝ _ (Cash.Proof.node qq163 qq165) qq179 qq189 qq165 (Cash.Proof.node qq165 qq179) qq196 (@Cash.Proof.aj ℝ qq7 qq165 qq179)
   have qq198 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq188 qq181) (Cash.Proof.node qq165 qq179)
   have qq199 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq181 qq188) qq197 qq198
   have qq201 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq56) rfl
   have qq202 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq77) rfl
   let qq203 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq56
   let qq204 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq77
   have qq205 := Cash.Proof.mulR _ _ _ _ _ _ qq201 qq202 (@Cash.Proof.aj ℝ qq7 qq203 qq204)
   have qq206 := Cash.Proof.normMul _ qq80 _ _ _ (@Cash.Proof.normNat ℝ qq7 16) qq75 qq205
   let qq207 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq62
   let qq208 := Cash.Proof.node qq203 qq207
   have qq209 := Cash.Proof.right0 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq207 qq203) (@Cash.Proof.aj ℝ qq7 qq208 qq204)
   have qq210 := Cash.Proof.normAdd _ _ _ _ _ (@Cash.Proof.normAtom ℝ qq7 qq4) qq206 qq209
   have qq211 := @Cash.Proof.cLeaf ℝ qq7 qq29 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq212 := @Cash.Proof.cLeaf ℝ qq7 qq33 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq213 := Cash.Proof.both _ _ _ _ _ _ _ qq211 qq212 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq214 := @Cash.Proof.aj ℝ qq7 qq208 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)
   have qq215 := @Cash.Proof.aj ℝ qq7 qq204 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq33)
   have qq216 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq208 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq29)) (Cash.Proof.node qq204 (Cash.Proof.leaf ⟨0, 1, 0⟩ qq33))
   have qq217 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 14)
   have qq218 := Cash.Proof.normSub (qq4 + 16 * Scale.fee P.s (Shape.vol I)) _ _ _ _ qq210 (Cash.Proof.normNeg _ _ _ qq28 qq213) (Cash.Proof.both _ _ _ _ _ _ _ qq214 qq215 qq216)
   have qq219 := Cash.Proof.certify Cash.Proof.Kind.ge _ _ _ qq218 (Arm.Loaded.floor (toLoaded h))
   have qq220 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq120 rfl
   have qq221 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) qq111 rfl
   have qq222 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) qq113 rfl
   let qq223 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq115
   let qq224 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq117
   have qq225 := Cash.Proof.mulL _ _ _ _ _ _ qq221 qq222 (@Cash.Proof.aj ℝ qq7 qq223 qq224)
   let qq226 := Cash.Proof.node qq223 qq224
   let qq227 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq122
   have qq228 := Cash.Proof.mulL _ _ _ _ _ _ qq225 qq220 (@Cash.Proof.aj ℝ qq7 qq226 qq227)
   have qq229 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) qq124 rfl
   have qq230 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) qq126 rfl
   let qq231 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq128
   let qq232 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq129
   have qq233 := Cash.Proof.mulL _ _ _ _ _ _ qq229 qq230 (@Cash.Proof.aj ℝ qq7 qq231 qq232)
   have qq234 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq226 qq227) (Cash.Proof.node qq231 qq232)
   have qq235 := Cash.Proof.hmul _ _ _ _ _ qq219 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq110 rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq228 qq233 qq234)
   have qq236 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq9) rfl
   have qq237 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) (@Cash.Proof.preL ℝ _ qq68 qq70 qq9 qq77 64 qq153) rfl
   let qq238 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq9
   have qq239 := @Cash.Proof.aj ℝ qq7 qq238 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq128)
   have qq240 := Cash.Proof.heqMul _ _ _ qq151 (Cash.Proof.mulL _ _ _ _ _ _ qq236 qq237 qq239)
   let qq241 := Cash.Proof.node qq238 qq227
   have qq242 := Cash.Proof.left1 _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq227 qq238) (@Cash.Proof.aj ℝ qq7 qq226 qq241)
   have qq243 := @Cash.Proof.cLeaf ℝ qq7 qq128 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have qq244 := @Cash.Proof.left0 ℝ _ qq231 qq232 (Cash.Proof.leaf ⟨0, 16, 0⟩ qq128) Cash.Proof.z qq232 qq243 (@Cash.Proof.azl ℝ qq7 qq232)
   have qq245 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq226 qq241) qq232
   have qq246 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq235 qq240 (Cash.Proof.both _ _ _ _ _ _ _ qq242 qq244 qq245)
   have qq247 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq177) rfl
   have qq248 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq157) rfl
   have qq249 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq159) rfl
   let qq250 := Cash.Proof.leaf ⟨1, 0, 0⟩ qq164
   have qq251 := Cash.Proof.mulL _ _ _ _ _ _ qq248 qq249 (@Cash.Proof.aj ℝ qq7 qq189 qq250)
   have qq252 := Cash.Proof.mLeaf _ _ _ (⟨16, 0, 0⟩) (⟨1, 0, 0⟩) (⟨16, 0, 0⟩) qq167 rfl
   have qq253 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (Cash.Proof.preL qq68 _ _ _ 64 qq169) rfl
   let qq254 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq171
   let qq255 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq173
   have qq256 := Cash.Proof.mulL _ _ _ _ _ _ qq252 qq253 (@Cash.Proof.aj ℝ qq7 qq254 qq255)
   let qq257 := Cash.Proof.node qq189 qq250
   let qq258 := Cash.Proof.node qq254 qq255
   have qq259 := Cash.Proof.mulL _ _ _ _ _ _ qq251 qq256 (@Cash.Proof.aj ℝ qq7 qq257 qq258)
   let qq260 := Cash.Proof.leaf ⟨0, 1, 0⟩ qq180
   have qq261 := @Cash.Proof.ajs ℝ qq7 (Cash.Proof.node qq257 qq258) qq260
   have qq262 := Cash.Proof.hmul Cash.Proof.Kind.ge _ _ _ _ qq246 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq27 rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq259 qq247 qq261)
   let qq263 := Cash.Proof.leaf ⟨16, 0, 0⟩ qq184
   have qq264 := @Cash.Proof.cLeaf ℝ qq7 qq162 (⟨16, 0, 0⟩) (⟨0, 16, 0⟩) rfl
   have qq265 := @Cash.Proof.left0 ℝ _ qq189 qq250 qq163 Cash.Proof.z qq250 qq264 (@Cash.Proof.azl ℝ qq7 qq250)
   have qq266 := @Cash.Proof.left0 ℝ _ qq257 qq258 qq163 qq250 (Cash.Proof.node qq250 qq258) qq265 (@Cash.Proof.aj ℝ qq7 qq250 qq258)
   have qq267 := @Cash.Proof.aj ℝ qq7 (Cash.Proof.node qq263 qq260) (Cash.Proof.node qq250 qq258)
   have qq268 := Cash.Proof.both _ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ qq7 qq260 qq263) qq266 qq267
   have qq269 := Cash.Proof.mLeaf _ _ _ (⟨0, 1, 0⟩) (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) (@Cash.Proof.epsL ℝ qq7 qq184) rfl
   have qq270 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 16, 0⟩) (⟨0, 16, 0⟩) qq186 rfl
   have qq271 := @Cash.Proof.mulL ℝ _ (Cash.Proof.leaf ⟨0, 1, 0⟩ Cash.Proof.eps) (Cash.Proof.leaf ⟨1, 0, 0⟩ qq161) qq188 qq263 qq163 (Cash.Proof.node qq263 qq163) qq269 qq270 (@Cash.Proof.aj ℝ qq7 qq263 qq163)
   have qq272 := Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ qq262 (Cash.Proof.heqMul _ _ _ qq194 qq271) qq268
   have qq273 := @Cash.Proof.cLeaf ℝ qq7 qq184 (⟨0, 16, 0⟩) (⟨16, 0, 0⟩) rfl
   have qq274 := @Cash.Proof.cLeaf ℝ qq7 qq180 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq275 := @Cash.Proof.both ℝ _ qq188 qq181 qq263 qq260 Cash.Proof.z Cash.Proof.z Cash.Proof.z qq273 qq274 (@Cash.Proof.azl ℝ qq7 Cash.Proof.z)
   have qq276 := @Cash.Proof.cLeaf ℝ qq7 qq164 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq277 := @Cash.Proof.aLeaf ℝ qq7 qq171 (⟨0, 26, 0⟩) (⟨16, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have qq278 := @Cash.Proof.cLeaf ℝ qq7 qq173 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let qq279 := Cash.Proof.leaf ⟨0, 10, 0⟩ qq171
   have qq280 := Cash.Proof.both _ _ _ _ _ _ _ qq277 qq278 (@Cash.Proof.azr ℝ qq7 qq279)
   have qq281 := Cash.Proof.both _ _ _ _ _ _ _ qq276 qq280 (@Cash.Proof.azl ℝ qq7 qq279)
   have qq282 := Cash.Proof.both _ _ _ _ _ _ _ qq275 qq281 (@Cash.Proof.azl ℝ qq7 qq279)
   have qq284 := Cash.Proof.preL qq55 _ _ _ 1 (@Cash.Proof.epsL ℝ qq7 qq9)
   have qq285 := Cash.Proof.mLeaf _ _ _ (⟨1, 0, 0⟩) (⟨0, 10, 0⟩) (⟨0, 10, 0⟩) qq284 rfl
   have qq287 := @Cash.Proof.cLeaf ℝ qq7 qq9 (⟨10, 0, 0⟩) (⟨0, 10, 0⟩) rfl
   have qq289 := fun (qq1 : ¬qq3 - 1 * qq4 ≤ qq6) => have qq109 := (Cash.Proof.certify Cash.Proof.Kind.gt _ _ _ qq108 (@Cash.Proof.negLE ℝ _ _ qq6 qq1) :); have qq132 := (Cash.Proof.hmul _ _ _ _ _ qq109 (Grains.Proof.pos
     (⟨1, 0, 0⟩) _ qq110 rfl) qq131 :); have qq156 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq132 (Cash.Proof.heqMul _ _ _ qq151 qq155) (@Cash.Proof.both ℝ _ _ _ _ _ _ _ _ (@Cash.Proof.left1 ℝ _ _ _ _ _ _ (@Cash.Proof.ajs ℝ _ _ _)
     (@Cash.Proof.aj ℝ _ _ _)) (@Cash.Proof.left0 ℝ _ _ _ _ _ _ (@Cash.Proof.cLeaf ℝ _ qq128 _ _ (@Eq.refl Bool true)) (@Cash.Proof.azl ℝ _ _)) (@Cash.Proof.aj ℝ _ _ _)) :); have qq183 := (Cash.Proof.hmul Cash.Proof.Kind.gt _ _ _ _ qq156
     (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq27 rfl) (Cash.Proof.mulL _ _ _ _ _ _ qq176 qq178 qq182) :); have qq200 := (Cash.Proof.hadd Cash.Proof.Kind.gt _ _ _ _ qq183 (Cash.Proof.heqMul _ _ _ qq194 qq190) qq199 :);
     have qq283 := (Cash.Proof.hadd Cash.Proof.Kind.gt Cash.Proof.Kind.ge _ _ _ qq200 qq272 qq282 :); have qq286 := (Grains.Proof.reduce Cash.Proof.Kind.gt (Cash.Proof.leaf ⟨1, 0, 0⟩ (Cash.Proof.pre qq55 1 Cash.Proof.eps)) (Cash.Proof.leaf
     ⟨0, 10, 0⟩ qq9) qq279 (Grains.Proof.pos (⟨1, 0, 0⟩) _ qq27 rfl) qq283 qq285 :); have qq288 := (Cash.Proof.hadd Cash.Proof.Kind.ge _ _ _ _ (Cash.Proof.hmul _ _ _ _ _ qq12 qq13 qq14) qq286 qq287 :); (Cash.Proof.hfalse qq288 :)
   exact Classical.byContradiction qq289)

lemma estimate (h : J.Runs T) (p : A.cut.Pair S V T) :
    V.wallet.cold ((A.compare k i).prod (b.proj 0 1)) ≤
      S.wallet.q.minusK b k + S.wallet.wire b i + S.wallet.q.diff a b
        - wr b + we b + 26 * P.s.fee I.vol := by
  rw [p.pre.minusK b k J.ub J.uk h.bu h.ku J.bk,
    p.pre.wire_two b i J.ub J.ui h.bu h.iu J.bi h.fuel,
    p.pre.diff a b A.x J.ub h.sub h.bu h.ab]
  exact h.quote p.post

end Trio.Runs
end Expedition
end OAI.NumberTheory.EllipticRank.IPC
